"""Verify the finite optical instrument with integer feasibility and enclosing integrals."""
import json
from decimal import Decimal as D, getcontext
from pathlib import Path

getcontext().prec = 65
ZERO, ONE, TWO = D(0), D(1), D(2)


def down(x):
    return x.next_minus()


def up(x):
    return x.next_plus()


def verify_series(series, capacity, subdivisions=64):
    z = D(series["spacing"][0]) / D(series["spacing"][1])
    p = D(series["exponent"][0]) / D(series["exponent"][1])
    batches = series["bins"]
    radius = z / (4 * len(batches) * subdivisions)
    # Dyadic subcells give exact decimal endpoints and midpoints.
    assert radius * (4 * len(batches) * subdivisions) == z and subdivisions & (subdivisions - 1) == 0
    l_lo = down((-z*z/2).exp())
    l_hi = up((-z*z/2).exp())
    log_lo = down(down((z*z).ln()) - z*z/2)
    log_hi = up(up((z*z).ln()) - z*z/2)
    scale_lo = down(down(p*log_lo).exp())
    scale_hi = up(up(p*log_hi).exp())
    # Archimedean rational bounds 333/106 < pi < 355/113.
    assert D('.39894')**2 * 2 * 355 < 113 and D('.39895')**2 * 2 * 333 > 106
    total_lo = total_hi = ZERO
    for index, batch in enumerate(batches):
        used = {}
        for j, a_num, b_num in batch:
            assert isinstance(j, int) and -3 <= j <= 3
            assert 0 < a_num <= capacity and 0 < b_num <= capacity
            used[j] = used.get(j, 0) + a_num
            used[j+1] = used.get(j+1, 0) + b_num
        assert max(used.values()) <= capacity
        for k in range(subdivisions):
            mid = (2*(index*subdivisions+k)+1)*radius
            for j, a_num, b_num in batch:
                a, b = D(a_num)/capacity, D(b_num)/capacity
                y = mid+j*z
                # y, radius, z and all dyadic effects are exact at this precision.
                e_lo, e_hi = down((z*y).exp()), up((z*y).exp())
                h_lo = down(b/up(a*e_hi))
                h_hi = up(b/down(a*e_lo))
                H_lo = down(l_lo + down((down(h_lo+down(ONE/h_hi)))/2))
                H_hi = up(l_hi + up((up(h_hi+up(ONE/h_lo)))/2))
                atten_lo = min(down(b/e_hi), down(a*e_lo))
                atten_hi = min(up(b/e_lo), up(a*e_hi))
                factor_lo = down(down((ONE-p)*up(H_hi.ln())).exp())
                factor_hi = up(up((ONE-p)*down(H_lo.ln())).exp())
                drift = (abs(y)+radius+p*z)*radius
                gauss_lo = down(down((-y*y/2-drift).exp())*D('.39894'))
                gauss_hi = up(up((-y*y/2+drift).exp())*D('.39895'))
                term_lo = down(down(down(gauss_lo*atten_lo)*scale_lo)*factor_lo)
                term_hi = up(up(up(gauss_hi*atten_hi)*scale_hi)*factor_hi)
                total_lo, total_hi = down(total_lo+term_lo), up(total_hi+term_hi)
    return down(4*radius*total_lo), up(4*radius*total_hi)


def check_gaussian_ceiling():
    # The unique nonzero root solves 1-b-exp(-2b)=0. Use a bracket after the maximum.
    lo, hi = D('.79681212'), D('.79681214')
    assert 1-lo-up((-2*lo).exp())>0 and 1-hi-down((-2*hi).exp())<0
    # At the root, 2b^2/(exp(2b)-1) = 2b(1-b), which decreases on this bracket.
    score_lo, score_hi = 2*hi*(1-hi), 2*lo*(1-lo)
    bits_lo = down(down(score_lo/(1+score_lo))/up(D(2).ln()))
    bits_hi = up(up(score_hi/(1+score_hi))/down(D(2).ln()))
    assert D('.3528857')<bits_lo<bits_hi<D('.3528859')
    return bits_lo, bits_hi


if __name__ == "__main__":
    catalog = json.loads(Path(__file__).with_name("packet-instrument-certificate.json").read_text())
    assert catalog["denominator"] == 2**32 and len(catalog["series"]) == 2
    for series, required in zip(catalog["series"], [D('.16405'), D('.06212')]):
        lo, hi = verify_series(series, catalog["denominator"], subdivisions=64)
        assert lo > required, (lo, hi)
        print("Spacing",series["spacing"],"exponent",series["exponent"],"transfer interval",format(lo,'.10f'),format(hi,'.10f'))
    lo, hi = check_gaussian_ceiling()
    print("Uniform two-packet capacity ceiling, ebits per squared margin:",format(lo,'.10f'),format(hi,'.10f'))
