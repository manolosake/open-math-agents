"""Verify the collective optical rate certificate using Python 3.10+.

Every state in a measurement tree is represented by the masses of its Bell
error words at the separable boundary and their first derivatives. Search
software and floating-point arithmetic are unnecessary for the certificate.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations
import json
from math import isqrt, prod
from pathlib import Path

FRAMES = tuple(permutations(range(3)))
GRID = 10**24


def symplectic(a, b):
    return ((((a >> 1) & b) ^ (a & (b >> 1))) & 0x55555555).bit_count() % 2


@lru_cache(None)
def error_coordinates(n, check):
    assert 1 <= n <= 4 and 0 < check < 4**n
    words = range(4**n)
    conjugate = next(p for p in words if symplectic(p, check))
    space = [p for p in words if p and not (symplectic(p, check) or symplectic(p, conjugate))]
    axes = []
    while space:
        x = space[0]
        z = next(p for p in space if symplectic(p, x))
        axes.append((x, z))
        space = [p for p in space if not (symplectic(p, x) or symplectic(p, z))]
    assert len(axes) == n - 1
    return [(symplectic(p, check), sum((symplectic(p, z) + 2*symplectic(p, x)) << (2*j)
                                       for j, (x, z) in enumerate(axes))) for p in words]


def condition(state, n, check, bit):
    mass, derivative = state
    kept = [0] * (4**(n-1))
    slope = kept.copy()
    for code, (sign, label) in enumerate(error_coordinates(n, check)):
        if sign == bit:
            kept[label] += mass[code]
            slope[label] += derivative[code]
    return kept, slope


def independent_product(first, second):
    p, v = first
    q, w = second
    return ([a*b for b in q for a in p],
            [v[i]*b + a*w[j] for j, b in enumerate(q) for i, a in enumerate(p)])


def raw_product(sites):
    state = ([1], [0])
    for row, amplitude in sites:
        state = independent_product(state, (row, [amplitude*p*(1 if j == 0 else -1)
                                                    for j, p in enumerate(row)]))
    assert sum(state[0]) == 20000**len(sites) and sum(state[1]) == 0
    return state


def branches(state, n, check, count):
    total = sum(state[0])
    for bit in (0, 1):
        child = condition(state, n, check, bit)
        yield bit, child, count*Q(sum(child[0]), total)


def read_pair(state, count):
    mass, slope = state
    k = max(range(4), key=mass.__getitem__)
    total = sum(mass)
    if total and 2*mass[k] == total:
        gain = Q(2*slope[k] - sum(slope), total)
        if gain > 0:
            shape = tuple(sorted(Q(2*mass[j], total) for j in range(4) if j != k))
            assert min(shape) > 0 and sum(shape) == 1
            yield count, gain, shape


def decode_two(plan, state, count):
    if isinstance(plan, int):
        if plan:
            for _, child, n_child in branches(state, 2, plan, count):
                yield from read_pair(child, n_child)
        return
    # Pairing identical posterior registers consumes two successes per attempt.
    first, check0, last0, check1, last1 = plan
    joint = independent_product(state, state)
    for sign, middle, n_middle in branches(joint, 4, first, count/2):
        check, final = (check1, last1) if sign else (check0, last0)
        if check:
            for bit, child, n_child in branches(middle, 3, check, n_middle):
                yield from decode_two(final[bit], child, n_child)


def input_row(shapes, type_index, frame):
    assert type(type_index) is int and 0 <= type_index < len(shapes)
    assert type(frame) is int and 0 <= frame < len(FRAMES)
    return (10000, *(shapes[type_index][i] for i in FRAMES[frame]))


def physical_rule(shapes, program, rule, *, aggregate=True):
    ids, frames, amplitudes = (rule[k] for k in ("inputs", "frames", "amplitudes"))
    den = rule["unit"]
    assert len(ids) == len(frames) == len(amplitudes) == 4
    assert all(type(v) is int and v > 0 for v in amplitudes + [den])
    sites = [(input_row(shapes, i, f), a) for i, f, a in zip(ids, frames, amplitudes)]
    supply = [(i, Q(1, 4), Q(a, den)) for i, a in zip(ids, amplitudes)]
    leaves = []
    first = program.get("first", 85)
    initial = raw_product(sites)
    for bit, mid, count in branches(initial, 4, first, Q(1, 4)):
        plan = program["branches"][f"4:{bit}"]
        if isinstance(plan, dict) and "split" in plan:
            assert first == 85
            first_group = [0, 1] if plan["split"] == 2 else plan["split"]
            assert len(first_group) == 2 and len(set(first_group)) == 2
            assert all(type(j) is int and 0 <= j < 4 for j in first_group)
            groups = [first_group, [j for j in range(4) if j not in first_group]]
            unit = [list(branches(raw_product([sites[j] for j in group]), 2, 5, Q(1)))
                    for group in groups]
            for left in (0, 1):
                right = bit ^ left
                p = unit[0][left][2]*unit[1][right][2]/4
                for side, sign in enumerate((left, right)):
                    flag = program["branches"][f"2:{sign}"]
                    assert flag in (0, 1)
                    if flag:
                        leaves.extend(read_pair(unit[side][sign][1], p))
            continue
        second, left, right = plan
        for syndrome, state, n_state in branches(mid, 3, second, count):
            follow = right if syndrome else left
            if isinstance(follow, dict) and "probe" in follow:
                j, frame, amp, check, end0, end1 = follow["probe"]
                assert type(amp) is int and amp > 0
                row = input_row(shapes, j, frame)
                supply.append((j, n_state, Q(amp, den)))
                head = independent_product(state, raw_product([(row, amp)]))
                for b, child, n_child in branches(head, 3, check, n_state):
                    leaves.extend(decode_two(end1 if b else end0, child, n_child))
            else:
                final = follow["join"] if isinstance(follow, dict) else follow
                leaves.extend(decode_two(final, state, n_state))
    if not aggregate:
        return supply, [(p, g/den, shape) for p, g, shape in leaves]
    grouped = defaultdict(Q)
    for p, g, shape in leaves:
        grouped[g/den, shape] += p
    return supply, [(p, g, w) for (g, w), p in sorted(grouped.items()) if p]


def ceildiv(a, b):
    return (a+b-1)//b


@lru_cache(None)
def power_interval(value, exponent):
    """Outward-rounded enclosure for a positive rational to a rational power."""
    n, d = exponent.numerator, exponent.denominator
    depth = d.bit_length()-1
    assert value > 0 and n > 0
    if d != 2**depth:
        radicand = GRID**d * value.numerator**n // value.denominator**n
        high = 1 << ((radicand.bit_length()+d-1)//d)
        low = 0
        while high-low > 1:
            middle = (low+high)//2
            if middle**d <= radicand:
                low = middle
            else:
                high = middle
        assert low**d <= radicand < high**d
        return Q(low, GRID), Q(high, GRID)
    integer, remainder = divmod(n, d)
    v = value**integer
    lo, hi = v.numerator*GRID//v.denominator, ceildiv(v.numerator*GRID, v.denominator)
    root_lo = value.numerator*GRID//value.denominator
    root_hi = ceildiv(value.numerator*GRID, value.denominator)
    for bit in range(depth-1, -1, -1):
        root_lo = isqrt(root_lo*GRID)
        prod_hi = root_hi*GRID
        root_hi = isqrt(prod_hi)
        root_hi += int(root_hi**2 < prod_hi)
        if remainder & (1 << bit):
            lo = lo*root_lo//GRID
            hi = ceildiv(hi*root_hi, GRID)
    return Q(lo, GRID), Q(hi, GRID)


def verify(certificate):
    shapes = certificate["types"]
    scales = [Q(*v) for v in certificate["scale_units"]]
    profiles = [tuple(Q(t, 10000) for t in z) for z in shapes]
    assert len(shapes) == len(scales) and min(scales) > 0
    assert all(sorted(z) == z and min(z) > 0 and sum(z) == 10000 for z in shapes)
    s = Q(*certificate["exponent"])
    assert 2 < s < Q(60993429, 16777216)
    slack = Q(999999, 1000000)
    balances = [Q(0)] * len(shapes)
    advances = []
    total_outputs = probes = split_count = use_count = 0
    for rule in certificate["rules"]:
        k = rule["frequency"]
        j_program = rule["program"]
        assert type(k) is int and k > 0
        assert type(j_program) is int and 0 <= j_program < len(certificate["programs"])
        program = certificate["programs"][j_program]
        uses, leaves = physical_rule(shapes, program, rule)
        probes += len(uses) - 4
        split_count += any(isinstance(v, dict) and "split" in v for v in program["branches"].values())
        assert len(rule["destinations"]) == len(leaves)
        assert sum(p for p, _, _ in leaves) <= 1
        for i, count, a in uses:
            balances[i] -= k*count*power_interval(a, s)[1]
        for target, (count, gain, form) in zip(rule["destinations"], leaves):
            assert type(target) is int and -1 <= target < len(shapes)
            if target == -1:
                continue
            wanted = profiles[target]
            beta = gain * slack * min(1, wanted[0]/form[0], sum(wanted[:2])/sum(form[:2]))
            for i, _, a in uses:
                advances.append(beta*scales[i]/(a*scales[target]))
            balances[target] += k*count*power_interval(beta, s)[0]
            total_outputs += 1
        use_count += k
    assert advances and min(advances) > 1
    smallest = min(balances)
    assert smallest > 0
    return dict(exponent=str(s), decimal=float(s), types=len(shapes),
                programs=len(certificate["programs"]), rules=len(certificate["rules"]),
                split_rules=split_count, optional_probe_histories=probes,
                retained_output_classes=total_outputs, scale_comparisons=len(advances),
                least_advance=str(min(advances)), combined_rule_frequency=use_count,
                floor_of_least_balance=smallest.numerator//smallest.denominator)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("certificate", type=Path, nargs="?",
                    default=Path(__file__).with_name("collective-syndrome-certificate.json"))
    args = ap.parse_args()
    print(json.dumps(verify(json.loads(args.certificate.read_text())), indent=2))
