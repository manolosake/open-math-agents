"""Cross-check the certificate's four decision programs in Pauli character space.

A character is E[(-1)**[P,error]], where [.,.] is the commutation parity.
Measuring S and observing bit b sends a surviving logical character L to
(char(lift(L)) + (-1)**b * char(lift(L) * S))/2. No four-site Bell-error
probability distribution is propagated by this implementation.
"""
import argparse
from collections import defaultdict
from fractions import Fraction
from functools import cache, reduce
from itertools import permutations
import json
from operator import xor
from pathlib import Path

from verify_collective_syndrome_rate import physical_rule


def commutes(a, b):
    parity = 0
    while a or b:
        local_a, local_b = a % 4, b % 4
        if local_a and local_b and local_a != local_b:
            parity ^= 1
        a //= 4
        b //= 4
    return not parity


@cache
def lifts(size, parity_check):
    # The basis convention is part of the decision-program file format.
    conjugate = next(w for w in range(1, size) if not commutes(w, parity_check))
    axes = []
    for w in range(1, size):
        if any(not commutes(w, v) for v in (parity_check, conjugate, *axes)):
            continue
        partner = next(u for u in range(1, size) if not commutes(u, w)
                       and all(commutes(u, v) for v in (parity_check, conjugate, *axes)))
        axes.extend((w, partner))
    assert 2**len(axes) == size // 4
    return [reduce(xor, (axis for i, axis in enumerate(axes) if (word >> i) & 1), 0)
            for word in range(size // 4)]


def combine(left, right):
    return [(a*b, da*b + a*db) for b, db in right for a, da in left]


def measure(table, parity_check):
    roots = lifts(len(table), parity_check)
    for sign in (1, -1):
        # The common factor 1/2 cancels from all later conditional ratios.
        sub = [(table[w][0] + sign*table[w ^ parity_check][0],
                table[w][1] + sign*table[w ^ parity_check][1]) for w in roots]
        probability = Fraction(sub[0][0], 2*table[0][0])
        yield sub, probability


def character_outputs(certificate, rule):
    frames = list(permutations(range(3)))
    words = []
    for i, frame, amplitude in zip(rule["inputs"], rule["frames"], rule["amplitudes"]):
        errors = certificate["types"][i]
        masses = (10000, *(errors[j] for j in frames[frame]))
        slopes = [m * (amplitude if j == 0 else -amplitude) for j, m in enumerate(masses)]
        site = []
        for k in range(4):
            signs = [1 if commutes(k, j) else -1 for j in range(4)]
            site.append((sum(s*m for s, m in zip(signs, masses)),
                         sum(s*d for s, d in zip(signs, slopes))))
        words.append(site)

    program = certificate["programs"][rule["program"]]
    assert program["first"] == 85
    branches = program["branches"]
    classes = defaultdict(Fraction)

    def save(table, frequency):
        # Inverse transform on the one surviving qubit.
        m, dm = zip(*table)
        rows = [[sum((1 if commutes(k, e) else -1)*v for k, v in enumerate(values))
                 for values in (m, dm)] for e in range(4)]
        mass, slope = zip(*rows)
        total = sum(mass)
        target = max(range(4), key=mass.__getitem__)
        if 2*mass[target] == total:
            gain = Fraction(2*slope[target]-sum(slope), total*rule["unit"])
            if gain > 0:
                profile = tuple(sorted(Fraction(2*m, total) for j, m in enumerate(mass)
                                       if j != target))
                classes[gain, profile] += frequency

    def remaining(table, frequency, plan):
        if isinstance(plan, int):
            if plan:
                for sub, probability in measure(table, plan):
                    save(sub, frequency*probability)
            return
        first, left, even, right, odd = plan
        for sign, (joined, p) in enumerate(measure(combine(table, table), first)):
            check, decisions = (right, odd) if sign else (left, even)
            if check:
                for bit, (sub, q) in enumerate(measure(joined, check)):
                    remaining(sub, frequency*p*q/2, decisions[bit])

    initial = reduce(combine, words)
    first_steps = list(measure(initial, program["first"]))
    for bit, (sub, p) in enumerate(first_steps):
        plan = branches[f"4:{bit}"]
        if isinstance(plan, dict):
            assert plan == {"split": 2}
            halves = [list(measure(combine(words[k], words[k+1]), 5)) for k in (0, 2)]
            for left_sign in (0, 1):
                signs = (left_sign, bit ^ left_sign)
                left, right = [half[sign] for half, sign in zip(halves, signs)]
                frequency = left[1]*right[1]/4
                for (table, _), sign in zip((left, right), signs):
                    if branches[f"2:{sign}"]:
                        save(table, frequency)
        else:
            for sign, (pair, q) in enumerate(measure(sub, plan[0])):
                remaining(pair, p*q/4, plan[1+sign])
    uses = [(i, Fraction(1, 4), Fraction(a, rule["unit"]))
            for i, a in zip(rule["inputs"], rule["amplitudes"])]
    return uses, [(p, g, w) for (g, w), p in sorted(classes.items())]


def crosscheck(certificate):
    count = 0
    for rule in certificate["rules"]:
        raw = physical_rule(certificate["types"], certificate["programs"][rule["program"]], rule)
        characters = character_outputs(certificate, rule)
        assert raw == characters
        count += len(characters[1])
    print(f"{len(certificate['rules'])} rules and {count} output classes agree exactly in both "
          "representations, including costs, frequencies, gains and Bell-error profiles.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("certificate", type=Path, nargs="?",
                    default=Path(__file__).with_name("collective-syndrome-certificate.json"))
    crosscheck(json.loads(ap.parse_args().certificate.read_text()))
