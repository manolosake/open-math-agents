"""Exact linear support identities and numerical fidelity checks for nonlinear filters."""
from fractions import Fraction as Q
from math import acos, log
from itertools import product

import numpy as np
from verify_cycle_checks import binomial_mask, occupied_support, physical_product


def all_codes(n):
    spaces={frozenset([0])}
    for w in range(1,1<<n):
        spaces.update({code|{v^w for v in code} for code in spaces if w not in code})
    return spaces


def linear_area():
    tested=0
    for n in range(1,5):
        for code in all_codes(n):
            k=len(code).bit_length()-1
            stats=[(sum(1 for w in code if not (w & ~S)).bit_length()-1,
                    occupied_support(code,S).bit_count()) for S in range(1<<n)]
            for z in (Q(1,6),Q(1,4),Q(1,2),Q(2,3)):
                sites=derivative=Q(0)
                for mask,(dim,count) in enumerate(stats):
                    weight=binomial_mask(n,mask,z)
                    j=mask.bit_count()
                    sites+=weight*count
                    derivative+=weight*dim*(j/z-(n-j)/(1-z))
                assert sites==z*derivative and sites<=k*z/(1-z)
                tested+=1
    print(f"{tested} exact rank and support area identities for all binary codes through four sites.")


def entropy(law):
    law=np.asarray(law)
    pos=law[law>0]
    return -float(pos@np.log(pos))


def root_fidelity(a,b):
    def root(matrix):
        vals,vec=np.linalg.eigh((matrix+matrix.T.conj())/2)
        assert min(vals)>-2e-11
        return (vec*np.sqrt(np.maximum(vals,0)))@vec.T.conj()
    u=root(a)
    return float(np.trace(root(u@b@u)).real)


def fiber_budget(words, pi, n, t):
    full=(1<<n)-1
    ent=entropy(pi)
    var=area=derivative=0.
    for S in range(1<<n):
        weight=binomial_mask(n,S,t)
        revealed=words & (full^S)
        posterior=np.bincount(revealed,weights=pi,minlength=1<<n)
        j=S.bit_count()
        derivative+=weight*(ent-entropy(posterior))*(j/t-(n-j)/(1-t))
        for i in range(n):
            if not (S&(1<<i)):
                continue
            more=np.bincount(revealed|(words & (1<<i)),weights=pi,minlength=1<<n)
            area+=weight*(entropy(more)-entropy(posterior))
            one=np.bincount(revealed,weights=pi*((words>>i)&1),minlength=1<<n)
            used=posterior>0
            var+=weight*np.sum(one[used]*(1-one[used]/posterior[used]))
    assert abs(area-t*derivative)<2e-10 and area<=t*ent/(1-t)+1e-12 and var<=area+1e-12
    return var


def nonlinear():
    rng=np.random.default_rng(20261202)
    t=.75
    checked=0
    for n in (3,4,5):
        for x in (.008,.045,.1):
            s,p,c=(2+x)/3,(1-x)/3,(1+2*x)/3
            delta=acos(c/(s*t))-acos(p/(s*t))
            for example in range(4):
                words=np.array([0]+[1<<j for j in range(n)]) if example==0 else np.sort(rng.choice(
                    1<<n,size=min(1<<n,2*n+example),replace=False))
                pi=rng.dirichlet(np.ones(len(words))*(.8+example))
                D=np.array([[(int(a)^int(b)).bit_count() for b in words] for a in words])
                amp=np.sqrt(np.outer(pi,pi))
                fidelity=root_fidelity(amp*(c/s)**D,amp*(p/s)**D)
                variance=fiber_budget(words,pi,n,t)
                assert 1-fidelity<=delta**2*variance/2+5e-11
                checked+=1
    for x in (.008,.045,.1):
        n=3
        A,B=[0,1,2,5,7],[0,2,3,6]
        weights=np.outer([.9,.4,1,.63,.71],[.5,1,.35,.79]).ravel()
        indices=[(a<<n)|b for a,b in product(A,B)]
        def branch(comparator):
            q=physical_product(x,n,comparator)[np.ix_(indices,indices)]*np.outer(weights,weights)
            return q/np.trace(q)
        phys,comp=branch(False),branch(True)
        assert np.allclose(phys.diagonal(),comp.diagonal())
        pi=phys.diagonal().reshape(len(A),len(B))
        s,p,c=(2+x)/3,(1-x)/3,(1+2*x)/3
        delta=acos(c/(s*t))-acos(p/(s*t))
        limit=.5*delta**2*t/(1-t)*min(entropy(pi.sum(0)),entropy(pi.sum(1)))
        assert 1-root_fidelity(phys,comp)<=limit+1e-11
    print(f"{checked} nonlinear word fibers and three full two-sided filtered states satisfy the root-fidelity bounds.")


if __name__=="__main__":
    linear_area()
    nonlinear()
