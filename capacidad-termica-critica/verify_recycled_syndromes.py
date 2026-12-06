"""Certify the yield when a failed near-doubling branch can return a weak pair.

All decisions use exact input masses and first derivatives at the separability
threshold. The assigned value of a returned input is the candidate net yield.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import json

import verify_syndrome_registers as pauli


PRICE = Q(35, 904)
RETURN_GAIN = Q(10001, 10000)


def value(counts):
    high, returned = counts
    return PRICE.denominator * high + PRICE.numerator * returned


def classify(table):
    total = pauli.mass(table)
    weight, derivative = max(table)
    if 2*weight < total:
        return "discard"
    assert 2*weight == total
    gain = Q(2*derivative-sum(d for _, d in table), total)
    if gain >= 2:
        return "advance"
    if gain >= RETURN_GAIN:
        return "return"
    return "discard"


@cache
def best(n, table):
    if n == 1:
        kind = classify(table)
        mass = pauli.mass(table)
        counts = (mass if kind == "advance" else 0, mass if kind == "return" else 0)
        return counts, kind
    optimum = (0, 0)
    decision = "discard"
    for check in range(1, 4**n):
        left, right = (best(n-1, pauli.child(table, side)) for side in pauli.split(n, check))
        counts = (left[0][0]+right[0][0], left[0][1]+right[0][1])
        if value(counts) > value(optimum):
            optimum = counts
            decision = [check, left[1], right[1]]
    return optimum, decision


def normalized(n, table):
    counts, tree = best(n, table)
    return tuple(Q(m, pauli.mass(table)) for m in counts), tree


def allocations():
    triples = pauli.triple(3, None)
    singles = [normalized(2, t) for t in triples]
    assert [v for v, _ in singles] == [(0, Q(5, 7)), (0, Q(5, 13))]
    profiles, decisions = {}, {}
    for i, j in ((0, 0), (0, 1), (1, 1)):
        counts, tree = normalized(4, pauli.pooled(triples[i], triples[j], 2, 2))
        separate = tuple(a+b for a, b in zip(singles[i][0], singles[j][0]))
        if value(separate) > value(counts):
            counts = separate
            tree = {"separate": [singles[i][1], singles[j][1]]}
        profiles[i,j] = counts
        decisions[f"{i}{j}"] = tree
    expected = {(0,0): (Q(3,14), Q(30,49)), (0,1): (Q(41,182), Q(16,91)),
                (1,1): (Q(0), Q(10,13))}
    assert profiles == expected
    for flags, counts in profiles.items():
        print(f"Flags {flags[0]}{flags[1]} give advanced {counts[0]}, returned {counts[1]}.")
    for name, weights in (
            ("Opposite first", {(0,1): Q(13,81), (0,0): Q(1,162)}),
            ("Equal only", {(0,0): Q(14,162), (1,1): Q(13,162)})):
        high, returned = (sum(w*profiles[k][v] for k, w in weights.items()) for v in (0,1))
        pooled_value = high+PRICE*returned
        assert pooled_value <= PRICE
        if name == "Opposite first":
            assert pooled_value == PRICE
            assert (high, returned) == (Q(85,2268), Q(127,3969))
        else:
            assert pooled_value == Q(1681,73224)
        print(f"{name} per raw input: advanced {high}, returned {returned}, "
              f"net {high/(1-returned)}.")
    assert PRICE/(Q(1,27)) == Q(945,904)
    print("Optimal assigned value per raw input: 35/904.")
    print("Ratio to the four-site near-doubling limit: 945/904.")
    return decisions


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write-policy", type=Path)
    file = parser.parse_args().write_policy
    trees = allocations()
    if file:
        file.write_text(json.dumps(trees, indent=2)+"\n")
    else:
        assert json.loads(Path(__file__).with_name("syndrome-recycling-policy.json").read_text()) == trees
