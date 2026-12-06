"""Exact Pauli decoders, permutation witnesses and finite-block statistics.

Run with Python 3.10 or later. The default also compares the supplied decision
trees with the exact optimum. All qubit counts and optimization results use
integers or fractions. The Gaussian-limit examples use floating point.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache, reduce
from itertools import product
import json
from math import erf, exp, lgamma, log, log1p, pi, sqrt
from operator import xor
from pathlib import Path


def symplectic(n, a, b):
    mask = (1 << n)-1
    return (((a & mask) & (b >> n)) ^ ((b & mask) & (a >> n))).bit_count() % 2


@cache
def split(n, check):
    """Pairs of parent labels representing each child label, for each of the two signs."""
    words = range(1, 4**n)
    partner = next(w for w in words if symplectic(n, w, check))
    space = [w for w in words if not (symplectic(n, w, check) or symplectic(n, w, partner))]
    xs, zs = [], []
    while space:
        x = space[0]
        z = next(w for w in space if symplectic(n, w, x))
        xs.append(x)
        zs.append(z)
        space = [w for w in space if not (symplectic(n, w, x) or symplectic(n, w, z))]
    lifts = [0]
    for v in xs+zs:
        lifts += [u ^ v for u in lifts]
    return tuple(tuple((u ^ f, u ^ f ^ check) for u in lifts) for f in (0, partner))


def child(table, pairs):
    return tuple((table[i][0]+table[j][0], table[i][1]+table[j][1]) for i, j in pairs)


def mass(table):
    return sum(a for a, _ in table)


def raw(n, x=None):
    a, b = (0, 1) if x is None else x.as_integer_ratio()
    table = []
    for word in range(4**n):
        weight = ((word % (1 << n)) | (word >> n)).bit_count()
        p = (3*(a+b))**(n-weight)*(b-a)**weight
        table.append((p, p*(n-2*weight) if x is None else 0))
    return tuple(table)


def triple(n, x):
    check = (1 << n)-1
    table = raw(n, x)
    return [child(table, side) for side in split(n, check)]


def pooled(left, right, n, m):
    out = []
    for w in range(4**(n+m)):
        xx, zz = w % 2**(n+m), w >> (n+m)
        i = xx % 2**n + (zz % 2**n)*2**n
        j = (xx >> n) + (zz >> n)*2**m
        a, b = left[i]
        c, d = right[j]
        out.append((a*c, b*c+a*d))
    return tuple(out)


def global_prefix(n, x):
    table = raw(n, x)
    first = 2**n-1
    second = first << n
    first_split = split(n, first)
    next_check = next(i for i, pair in enumerate(first_split[0]) if second in pair)
    return [child(child(table, a), b) for a in first_split for b in split(n-1, next_check)]


def optimizer(*, x=None, target=None):
    def terminal(table):
        total = mass(table)
        best, slope = max(table)
        if x is None:
            assert 2*best <= total
            if 2*best < total:
                return 0
            excess = 2*slope-sum(b for _, b in table)
            if target == Q(199, 100):
                assert 100*excess != 199*total
        else:
            excess = 2*best-total
        if target is not None:
            return total if excess >= target*total else 0
        return Q(max(0, excess)**2, total)

    @cache
    def solve(n, table):
        if n == 1:
            return terminal(table), 0
        value, selected = -1, 0
        for check in range(1, 4**n):
            score = sum(solve(n-1, child(table, side))[0] for side in split(n, check))
            if score > value:
                value, selected = score, check
        return value, selected

    def tree(n, table):
        value, check = solve(n, table)
        if n == 1:
            return bool(value)
        if value == 0:
            return False
        return [check, *(tree(n-1, child(table, side)) for side in split(n, check))]

    return solve, tree


def klein_orbits():
    sites = ((1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0))
    checked = 0
    for w in product(range(4), repeat=4):
        s = reduce(xor, w, 0)
        if s == 0:
            continue
        def quotient(v):
            return min(tuple(i ^ a for i in v) for a in range(4))
        orbit = {quotient(w)}
        for perm in sites:
            moved = tuple(w[i] for i in perm)
            diff = tuple(a ^ b for a, b in zip(w, moved))
            predicted = tuple(s if i in (0, perm[0]) else 0 for i in range(4))
            assert quotient(diff) == quotient(predicted)
            orbit.add(quotient(moved))
        assert len(orbit) == 4
        checked += 1
    assert checked == 192
    return checked


def pooling(x=None, tangent_target=Q(2)):
    sides = triple(3, x)
    totals = list(map(mass, sides))
    p0, p1 = [Q(m, sum(totals)) for m in totals]
    target = tangent_target if x is None else Q(199, 100)*x
    solve, tree = optimizer(x=x, target=target)
    assert all(solve(2, t)[0] == 0 for t in sides)
    rates, policies = [], {}
    for i, j in ((0, 0), (0, 1), (1, 1)):
        table = pooled(sides[i], sides[j], 2, 2)
        rates.append(Q(solve(4, table)[0], totals[i]*totals[j]))
        policies[f"{i}{j}"] = tree(4, table)
    a, b, c = rates
    same = (p0*a+p1*c)/6
    mixed = (p1*b + (p0-p1)*a/2)/3
    return rates, same, mixed, policies


def censored_limit(a, u):
    normal = lambda z: (1+erf(z/sqrt(2)))/2
    density = lambda z: exp(-z*z/2)/sqrt(2*pi)
    low = normal(a-u)
    return low*log(low/normal(a)) + u*u*(1-low)/2 + u*density(a-u)


def censored_binomial(n, a, u):
    p = (1+u/sqrt(n))/2
    left = right = tail = 0.
    for j in range(n+1):
        comb = lgamma(n+1)-lgamma(j+1)-lgamma(n-j+1)
        p0 = exp(comb-n*log(2))
        p1 = exp(comb+j*log(p)+(n-j)*log1p(-p))
        if (2*j-n)/sqrt(n) < a:
            left += p0
            right += p1
        else:
            tail += p1*(j*log(2*p)+(n-j)*log(2*(1-p)))
    return right*log(right/left)+tail


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write-policy", type=Path)
    args = ap.parse_args()
    assert klein_orbits() == 192
    rates, same, mixed, policies = pooling()
    assert rates == [Q(3,14), Q(41,182), Q(0)]
    assert (same, mixed, mixed/same) == (Q(1,54), Q(85,2268), Q(85,42))
    assert pooling(tangent_target=Q(199,100))[:3] == (rates, same, mixed)
    file = Path(__file__).with_name("syndrome-pooling-policy.json")
    if args.write_policy:
        args.write_policy.write_text(json.dumps(policies, indent=2)+"\n")
    else:
        assert json.loads(file.read_text()) == policies
    print("All 192 nonzero-syndrome four-site words obey the translation identity.")
    print("Doubling probabilities conditional on 00, 01, 11:", *(str(x) for x in rates))
    print("Raw-pair yields and their ratio:", same, mixed, mixed/same)
    for x in (Q(1,1000), Q(1,100)):
        rates_x, old, new, _ = pooling(x)
        print(f"At x={x} the ratio for target 1.99 x is {float(new/old):.9f}.")
    for x in (None, Q(1,6)):
        conditional = global_prefix(6, x)
        solve, _ = optimizer(x=x)
        numerators = [solve(4, t)[0] for t in conditional]
        expected = [Q(1728,1769), Q(1776,1183)] if x is None else [
            Q(240968785707,5845344840032), Q(2544699417,51462900832)]
        scores = [v/mass(t) for t, v in zip(conditional, numerators)]
        assert scores == [expected[0], *([expected[1]]*3)]
        combined = sum(numerators)/sum(map(mass, conditional))
        print("Six-pair conditional scores at", "first order" if x is None else x,
              str(scores[0]), str(scores[1]), "and pooled score", str(combined))
        if x is None:
            assert sum(numerators[1:])/sum(numerators) == Q(1073,1307)
    for a in (-1,0,1,2):
        exact = censored_limit(a,1)
        approximation = censored_binomial(16384,a,1)
        assert abs(exact-approximation) < .004
        print(f"Censored Gaussian divergence at a={a}, u=1: {exact:.8f} nats "
              f"(finite binomial {approximation:.8f}).")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    main()
