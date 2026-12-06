"""Exhaustive marginal-release test for the two-triple distillation protocol.

At any node the decoder may release all qualifying, mutually compatible logical
qubit pairs, in any Clifford frame. Outcomes have the potential of an advancing
pair or of a return, as in the supplied six-site pooling manuscript.
"""
from fractions import Fraction as Q
from functools import cache
import numpy as np
import verify_syndrome_registers as parity


RETURN_PRICE = Q(35,904)
RETURN_CUTOFF = Q(10001,10000)


@cache
def geometry(n):
    size = 4**n
    # Each nondegenerate two-dimensional plane has one sorted nonzero triple.
    planes = [(a,b,a^b) for a in range(1,size) for b in range(a+1,size)
              if b < (a^b) and parity.symplectic(n,a,b)]
    chars = np.array([[1-2*parity.symplectic(n,a,b) for b in range(size)]
                      for a in range(size)],dtype=np.int64)
    return planes,np.array(planes),chars


def price(counts):
    high,low=counts
    return high*RETURN_PRICE.denominator+low*RETURN_PRICE.numerator


def terminal(n,table):
    planes,indices,transform=geometry(n)
    current=np.asarray(table,dtype=np.int64)
    mass=int(current[:,0].sum())
    chars=transform @ current
    slopes=np.full(len(planes),-100*mass,dtype=np.int64)
    for s,t in ((1,1),(1,-1),(-1,1),(-1,-1)):
        # This contrast is twice the signed unnormalized Bell advantage.
        contrast=s*chars[indices[:,0]]+t*chars[indices[:,1]]+s*t*chars[indices[:,2]]-chars[0]
        assert np.all(contrast[:,0]<=0)
        slopes=np.maximum(slopes,np.where(contrast[:,0]==0,contrast[:,1],-100*mass))
    returns={}
    for i,g in enumerate(slopes):
        if g>=4*mass:
            returns[i]=(1,0)
        elif int(g)*RETURN_CUTOFF.denominator >= 2*mass*RETURN_CUTOFF.numerator:
            returns[i]=(0,1)

    def compatible(i,j):
        return all(not parity.symplectic(n,a,b) for a in planes[i][:2] for b in planes[j][:2])

    def pack(remaining):
        best=(0,0)
        for k,i in enumerate(remaining):
            subset=[j for j in remaining[k+1:] if compatible(i,j)]
            a,b=pack(subset)
            option=(a+returns[i][0],b+returns[i][1])
            if price(option)>price(best):best=option
        return best

    a,b=pack(list(returns))
    return a*mass,b*mass


@cache
def solve(n,table):
    best=terminal(n,table)
    if n==1:return best
    for h in range(1,4**n):
        left,right=(solve(n-1,parity.child(table,side)) for side in parity.split(n,h))
        option=(left[0]+right[0],left[1]+right[1])
        if price(option)>price(best):best=option
    return best


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    triples=parity.triple(3,None)
    expected={(0,0):(Q(3,14),Q(30,49)),(0,1):(Q(41,182),Q(16,91)),(1,1):(0,Q(10,13))}
    for (i,j),wanted in expected.items():
        table=parity.pooled(triples[i],triples[j],2,2)
        best=tuple(Q(v,parity.mass(table)) for v in solve(4,table))
        assert best==wanted
        print(f"Full marginal release on flags {i}{j}: advanced {best[0]}, returned {best[1]}.")
    for n in (1,2,3,4):
        assert len(geometry(n)[0])==((4**n-1)*2**(2*n-1))//6
    H=Q(13,81)*expected[0,1][0]+Q(1,162)*expected[0,0][0]
    R=Q(13,81)*expected[0,1][1]+Q(1,162)*expected[0,0][1]
    assert H/(1-R)==RETURN_PRICE
    print(f"Net near-doubling yield {RETURN_PRICE}, allowing all compatible terminal marginals.")
