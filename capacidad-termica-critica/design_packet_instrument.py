"""Design candidate optical edge allocations by linear programming at bin centers."""
import argparse
import json
from fractions import Fraction
from math import floor
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def allocate(spacing, offset, exponent, units):
    levels, ratios = [], []
    variation = np.exp(np.arange(-100, 101)*np.log(2)/10)
    for level in range(-3, 4):
        e = np.exp((offset+level*spacing)*spacing)
        candidates = np.unique(np.r_[e*variation, e**2, 1, e])
        levels.extend([level]*len(candidates))
        ratios.extend(candidates)
    level, ratio = np.array(levels), np.array(ratios)
    left = np.minimum(1, 1/ratio)
    right = ratio*left
    columns = np.arange(len(level))
    budget = coo_matrix((np.r_[left,right], (np.r_[level+3,level+4],
                        np.r_[columns,columns])), shape=(8,len(level))).tocsr()
    y = offset+level*spacing
    gaussian = np.exp(-y*y/2)/np.sqrt(2*np.pi)
    e, l = np.exp(y*spacing), np.exp(-spacing*spacing/2)
    h = ratio/e
    gain = gaussian*np.minimum(right/e,left*e)*(spacing*spacing*l)**exponent
    gain *= (l+(h+1/h)/2)**(1-exponent)
    result = linprog(-gain, A_ub=budget, b_ub=np.ones(8), bounds=(0,None), method="highs")
    if not result.success:
        raise RuntimeError(result.message)
    edges = []
    for j, a, b, mass in zip(level,left,right,result.x):
        if mass > 1e-8:
            left_units = floor((mass*a)*(1-2e-7)*units)
            right_units = floor((mass*b)*(1-2e-7)*units)
            if min(left_units,right_units)>0:
                edges.append([int(j),left_units,right_units])
    return edges


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="Write the candidate certificate to this file.")
    args = parser.parse_args()
    bins, units = 128, 2**32
    series = []
    for z,p in [(Fraction(57,40),Fraction(2)),(Fraction(3,2),Fraction(7397,2048))]:
        allocations = [allocate(float(z),float(z)*(i+.5)/(2*bins),float(p),units)
                       for i in range(bins)]
        series.append({"spacing":[z.numerator,z.denominator],
                       "exponent":[p.numerator,p.denominator],"bins":allocations})
    args.output.write_text(json.dumps({"denominator":units,"series":series},
                                      separators=(",",":"))+"\n")


if __name__=="__main__":
    main()
