"""Test actual Mordell-Weil points on surviving lines, including all torsion translates."""

import argparse
import json
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from math import isqrt

from rank_sieve import is_square, pari


def points_for_roots(roots, multiple):
    base, b, c = roots
    e, f = b-base, c-base
    curve = pari.ellinit([0,-e-f,0,e*f,0])
    rank = pari.ellrank(curve)
    generators = list(rank[3])[:2]
    order, factors, torsion = pari.elltors(curve)
    torsion_points = []
    for indices in product(*(range(int(n)) for n in factors)):
        p = pari([0])
        for q, index in zip(torsion, indices):
            p = pari.elladd(curve, p, pari.ellmul(curve, q, index))
        torsion_points.append(p)
    assert len(torsion_points) == int(order)
    tables = [[pari.ellmul(curve,g,i) for i in range(-multiple,multiple+1)]
              for g in generators]
    for terms in product(*tables):
        p = pari([0])
        for term in terms:
            p = pari.elladd(curve,p,term)
        for translate in torsion_points:
            q = pari.elladd(curve,p,translate)
            if len(q) == 2:
                yield Fraction(str(q[0]))+base


def search(m, n, multiple):
    shifts = sorted({0,m*m,n*n,(n-m)**2,(n+m)**2})
    seen = set()
    positive_x = 0
    five_squares = []
    for triple in combinations(shifts,3):
        for x in points_for_roots(triple,multiple):
            if x in seen:
                continue
            seen.add(x)
            if x < shifts[-1] or not is_square(x):
                continue
            positive_x += 1
            if all(is_square(x-d) for d in shifts):
                denominator = Fraction(isqrt(x.numerator), isqrt(x.denominator))
                u, v = m/denominator, n/denominator
                assert all(is_square(1-w*w) for w in (u,v,u+v,u-v))
                five_squares.append([str(u),str(v)])
    return dict(m=m,n=n,x_values=len(seen),candidate_squares=positive_x,
                witnesses=five_squares)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ratios",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--multiple",type=int,default=4)
    args = parser.parse_args()
    pari.allocatemem(64_000_000,400_000_000,silent=True)
    with args.ratios.open() as rows, args.output.open("w") as out:
        for row in rows:
            case = json.loads(row)
            if case["kind"] == "survivor":
                result = search(case["m"],case["n"],args.multiple)
                print(json.dumps(result),file=out,flush=True)
                if result["witnesses"]:
                    print(result,flush=True)
