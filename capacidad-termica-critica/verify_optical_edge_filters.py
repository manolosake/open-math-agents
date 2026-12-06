"""Check the optical edge instrument, its path optimum and certified transfer factors."""
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from itertools import product
from math import exp, pi, sqrt

import numpy as np


D = Decimal
getcontext().prec = 55


def lo(x):
    return x.next_minus()


def hi(x):
    return x.next_plus()


def abs_range(a, b):
    return (D(0) if a <= 0 <= b else min(abs(a), abs(b)), max(abs(a), abs(b)))


def interval_cell(z, left, right, last, original):
    """Outward enclosures; endpoints and Gaussian exponents here are terminating decimals."""
    capacity, weight = {}, {}
    for j in range(-last, last+2):
        a, b = abs_range(left+(j-D(".5"))*z, right+(j-D(".5"))*z)
        capacity[j] = lo((-b*b/2).exp()), hi((-a*a/2).exp())
    for j in range(-last, last+1):
        a, b = abs_range(left+j*z, right+j*z)
        weight[j] = lo((z*z/8-b*z/2).exp()), hi((z*z/8-a*z/2).exp())
    def minimum(c, v):
        return min(c[0],v[0]), min(c[1],v[1])
    def leftover(c, f):
        return max(D(0),lo(c[0]-f[1])), max(D(0),hi(c[1]-f[0]))
    if original:
        flows = {j:minimum(capacity[j],capacity[j+1]) for j in range(-last,last+1) if j%2==0}
    else:
        flows = {0:minimum(capacity[0],capacity[1])}
        for direction, inner in ((-1,0),(1,1)):
            residual = leftover(capacity[inner], flows[0])
            for k in range(1,last+1):
                j = direction*k
                outer = j if direction<0 else j+1
                flows[j] = minimum(residual,capacity[outer])
                residual = leftover(capacity[outer],flows[j])
    lower = upper = D(0)
    for j,f in flows.items():
        lower=lo(lower+lo(f[0]*weight[j][0]))
        upper=hi(upper+hi(f[1]*weight[j][1]))
    return lower,upper


def certify(z, original=False, bins=2048, last=6):
    lower = upper = D(0)
    ds = z/(2*bins)
    for i in range(bins):
        a,b=interval_cell(z,ds*i,ds*(i+1),last,original)
        lower,upper=lo(lower+a),hi(upper+b)
    llo,lhi=lo((-z*z/2).exp()),hi((-z*z/2).exp())
    # 333/106 < pi < 355/113 implies these two strict Gaussian bounds.
    assert D("0.39894")**2*2*355 < 113 and D("0.39895")**2*2*333 > 106
    low=lo(lo(lo(lower*(2*ds))*D("0.39894"))*lo(1+llo))
    high=hi(hi(hi(upper*(2*ds))*D("0.39895"))*hi(1+lhi))
    if original:
        # Omitted disjoint edge centers have |y| >= (last+1/2)z.
        tail=hi(4*hi((-((last+D(".5"))*z)**2/2).exp()))
        high=hi(high+tail)
    slope_lo=lo(lo(z*z*llo)/hi(1+lhi))
    slope_hi=hi(hi(z*z*lhi)/lo(1+llo))
    return low,high,lo(lo(low*slope_lo)*slope_lo),hi(hi(high*slope_hi)*slope_hi)


def filter_matrices():
    cases=0
    for z,t,s in product((1.0,1.5),(.88,.97,1.),(-.42,.23)):
        def g(y):
            return exp(-y*y/(2*t))/sqrt(2*pi*t)
        c,l=exp(-t*z*z/2),exp(-z*z/(2*t))
        capacity={j:g(s+(j-.5)*z) for j in range(-5,7)}
        f={0:min(capacity[0],capacity[1])}
        for direction,inner in ((-1,0),(1,1)):
            remainder=capacity[inner]-f[0]
            for k in range(1,6):
                j=direction*k
                outer=j if direction<0 else j+1
                f[j]=min(remainder,capacity[outer])
                remainder=capacity[outer]-f[j]
        assert all(f.get(j-1,0)+f.get(j,0)<=v+1e-14 for j,v in capacity.items())
        branch_sum=0
        for j,flow in f.items():
            if flow<=0: continue
            y=s+j*z
            e=exp(y*z/t)
            block=np.diag([g(y),g(y+z),g(y-z),g(y)])/2
            block[0,3]=block[3,0]=c*g(y)/2
            q=flow/capacity[j]
            bob=np.diag(np.sqrt([q,e*q]))
            alice=np.diag(np.sqrt([min(1,e),min(1,1/e)]))
            local=np.kron(alice,bob)
            out=local@block@local.T
            target=np.diag([1,l,l,1]).astype(float)
            target[0,3]=target[3,0]=c
            assert np.allclose(out/out.trace(),target/(2*(1+l)),rtol=1e-12,atol=1e-12)
            predicted=flow*(1+l)*exp(z*z/(8*t)-abs(y)*z/(2*t))
            assert abs(out.trace()-predicted)<1e-13
            branch_sum+=out.trace(); cases+=1
        assert branch_sum<=sum(g(s+j*z) for j in range(-9,10))+1e-12
    return cases


def exact_path_optima():
    """A separate path dynamic program visits all breakpoints of its piecewise linear value."""
    checked=0
    for l in (Q(1,4),Q(1,3),Q(2,5)):
        for e in (Q(1),Q(5,4),Q(3,2),1/l):
            cap={j:l**(j*(j-1))/e**j for j in range(-5,7)}
            weight={j:(l**j if j>=0 else e*l**(-j)) for j in range(-5,6)}
            top=min(cap[0],cap[1])
            knots={Q(0),top}
            def value(initial):
                reward=initial
                for first,step in ((0,-1),(1,1)):
                    previous=initial
                    for k in range(1,6):
                        inner=first+(k-1)*step
                        previous=min(cap[inner]-previous,cap[inner+step])
                        reward+=previous*weight[step*k]
                return reward
            for first,step in ((0,-1),(1,1)):
                alternating=Q(0)
                for i in range(6):
                    alternating+=(-1)**i*cap[first+i*step]
                    if 0<=alternating<=top: knots.add(alternating)
            assert value(top)==max(value(v) for v in knots)
            checked+=1
    return checked


if __name__=="__main__":
    print(f"{filter_matrices()} positive optical branch matrices reproduce the same normalized state.")
    print(f"{exact_path_optima()} independent rational finite-path breakpoint checks agree with center-first allocation.")
    half=certify(D("1.5"))
    old=certify(D("1.5"),original=True)
    alt=certify(D("1.425"))
    assert half[0]>D("0.532") and old[1]<D("0.447")
    assert half[0]/old[1]>D("1.19") and alt[2]>D(".163")
    for name,values in (("fixed doublets z=3/2",old),("overlapping edges z=3/2",half),
                        ("overlapping edges z=57/40",alt)):
        print(name, "P and P*kappa^2:", ", ".join(f"{v:.9f}" for v in values))
