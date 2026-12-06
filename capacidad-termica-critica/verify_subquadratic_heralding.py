"""Exact finite checks for the subquadratic heralding bounds.

All assertions use rational arithmetic, including the instrument's completion
and the cutoff at which its second effect coefficient falls below one.
"""
from fractions import Fraction as Q
from math import comb, log


def upper_tail(n, p, cutoff):
    return sum(comb(n,i)*p**i*(1-p)**(n-i) for i in range(max(0,cutoff),n+1))


def threshold(n, p):
    for d in range(n+1):
        if (1+p)**(n-d)*(1-2*p)**d <= 1:
            return d
    raise AssertionError("No valid cutoff")


def check(n, p, x):
    c = Q(7,2)
    cutoff = threshold(n,p)
    r = (1-2*p)/(1-p)
    s = (1-2*p)*(1-x)/3
    e = [c*upper_tail(d,1-2*p,cutoff)
         + (int(d>=cutoff))*(1+p)**(n-d)*(1-2*p)**d for d in range(n+1)]
    assert all(0<=v<=c+1 for v in e)
    effective_success = effective_excess = a1 = ax = Q(0)
    for t in range(n+1):
        choose = comb(n,t)*p**t*(1-p)**(n-t)
        valid = upper_tail(n-t,r*(1-x)/3,cutoff)
        a1 += choose*valid
        ax += choose*valid*(1+x)**t
        effective_success += choose*valid*(c+(1+x)**t)
        if t>=2:
            effective_excess += choose*valid*Q(2**t+1,2**t-2)*((1+x)**t-1)

    def marked_sum(v):
        scale = 1-p+p*v
        return scale**n*upper_tail(n,s/scale,cutoff)

    assert a1==marked_sum(Q(1)) and ax==marked_sum(1+x)
    assert effective_success==c*a1+ax
    mismatch = (1-x)/3
    assert effective_success == sum(comb(n,i)*mismatch**i*(1-mismatch)**(n-i)*w
                                    for i,w in enumerate(e))
    assert abs(effective_excess-(ax-a1)) <= (x*n*p*(1-p)**(n-1)
                                               +6*(1-p+p*(1+x)/2)**n)
    return len(e)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    cases = [(n,p,x) for n in (4,8,13,19,27) for p in (Q(1,7),Q(1,5),Q(2,7))
             for x in (Q(1,25),Q(1,5))]
    effects = sum(check(*case) for case in cases)
    print(f"{len(cases)} exact instruments and {effects} count-effect evaluations passed.")
    print("Optical necessary coefficient for f=0.90 and p >= delta:",log(9)**2/8)
