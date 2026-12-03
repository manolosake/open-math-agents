"""Test the simultaneous-square elliptic quotients of a normalized rational sine ratio."""

import argparse
import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt
from pathlib import Path

from cypari import pari


def is_square(value):
    return (value >= 0 and isqrt(value.numerator) ** 2 == value.numerator
            and isqrt(value.denominator) ** 2 == value.denominator)


@lru_cache(maxsize=None)
def examine_curve(gap1, gap2):
    """Translate the smallest root to zero. Return only a certified rank-zero result."""
    curve = pari.ellinit([0, -gap1-gap2, 0, gap1*gap2, 0])
    rank = pari.ellrank(curve)
    if int(rank[1]) != 0:
        return None
    order, factors, generators = pari.elltors(curve)
    points = set()
    for exponents in product(*(range(int(n)) for n in factors)):
        point = pari([0])
        for generator, exponent in zip(generators, exponents):
            point = pari.elladd(curve, point, pari.ellmul(curve, generator, exponent))
        points.add(tuple(Fraction(str(c)) for c in point))
    assert len(points) == int(order)
    for point in points:
        if len(point) == 2:
            x, y = point
            assert y*y == x*(x-gap1)*(x-gap2)
    return sorted({point[0] for point in points if len(point) == 2})


def test_triplet(shifts, roots):
    base, second, third = roots
    # Normalizing a common square divisor reuses isomorphic curves.
    g = gcd(second-base, third-base)
    square_divisor = 1
    for prime, power in pari.factorint(g).python():
        square_divisor *= prime ** (power//2)
    scale = square_divisor ** 2
    gap1, gap2 = (second-base)//scale, (third-base)//scale
    abscissas = examine_curve(gap1, gap2)
    if abscissas is None:
        return None
    valid = []
    for x in abscissas:
        original_x = base + scale*x
        if original_x > 0 and all(is_square(original_x-d) for d in shifts):
            valid.append(str(original_x))
    return dict(roots=roots, scale=scale, model=[0,-gap1-gap2,0,gap1*gap2,0],
                torsion_x=[str(x) for x in abscissas], valid=valid)


def inspect_ratio(m, n):
    shifts = sorted({0,m*m,n*n,(n-m)**2,(n+m)**2})
    # Every previous pair test corresponds to a triple containing zero.
    triples = list(combinations(shifts,3))
    for triple in triples:
        result = test_triplet(shifts,triple)
        if result is not None:
            return dict(m=m, n=n, kind="witness" if result["valid"] else
                        ("pair" if triple[0]==0 else "new triple"), **result)
    return dict(m=m,n=n,kind="survivor")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound",type=int)
    parser.add_argument("output",type=Path)
    args = parser.parse_args()
    pari.allocatemem(64_000_000,400_000_000,silent=True)
    with args.output.open("w") as output:
        for n in range(2,args.bound+1):
            for m in range(1,n):
                if gcd(m,n)==1:
                    result = inspect_ratio(m,n)
                    print(json.dumps(result),file=output,flush=True)
                    if result["kind"]=="witness":
                        print(result,flush=True)


if __name__ == "__main__":
    main()
