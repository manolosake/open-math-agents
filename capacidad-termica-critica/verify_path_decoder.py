"""Complementary Pauli comparisons on a path of three-site checks.

The transfer calculation and the independent physical-word enumeration use
integer masses at the separable boundary and their first derivatives.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product


def weight(bit, phase):
    return (3, 3) if bit == phase == 0 else (1, -1)


def plus(v,w):
    return v[0]+w[0], v[1]+w[1]


def times(v,w):
    return v[0]*w[0], v[1]*w[0]+v[0]*w[1]


def transfer(m, y, p0, ell):
    """Sorted by twice the logical phase index plus the logical bit."""
    answer=[]
    for logical_phase in (0,1):
        phase_pattern=p0^(ell*logical_phase)
        states={(a,0,0):(1,0) for a in (0,1)}
        for j in range(m):
            new=defaultdict(lambda:(0,0))
            for (a,b,parity),value in states.items():
                nxt_parity=parity^(a*((ell>>j)&1))
                for a1,b1 in product(range(2), repeat=2):
                    vertex=weight(a,((phase_pattern>>j)&1)^b^b1)
                    leaf=weight(((y>>j)&1)^a^a1,b1)
                    key=a1,b1,nxt_parity
                    new[key]=plus(new[key],times(value,times(vertex,leaf)))
            states=new
        totals=[(0,0),(0,0)]
        for (a,b,parity),value in states.items():
            final=parity^(a*((ell>>m)&1))
            vertex=weight(a,((phase_pattern>>m)&1)^b)
            totals[final]=plus(totals[final],times(value,vertex))
        answer.extend(totals)
    return answer


def physical(m, ell):
    n=2*m+1
    totals=defaultdict(lambda:[(0,0) for _ in range(4)])
    for e,z in product(range(1<<n),repeat=2):
        y=sum((((e>>(2*i))&7).bit_count()%2)<<i for i in range(m))
        pcode=0
        for j in range(m+1):
            g=1<<(2*j)
            if j>0:
                g|=1<<(2*j-1)
            if j<m:
                g|=1<<(2*j+1)
            pcode|=((z&g).bit_count()%2)<<j
        p0=min(pcode,pcode^ell)
        logical_phase=int(p0!=pcode)
        vertices=sum(((e>>(2*j))&1)<<j for j in range(m+1))
        idx=2*logical_phase+(vertices&ell).bit_count()%2
        w=(e|z).bit_count()
        val=3**(n-w)
        totals[y,p0][idx]=plus(totals[y,p0][idx],(val,(n-2*w)*val))
    return totals


def tangent(records):
    mass=sum(a for a,_ in records)
    derivative=sum(b for _,b in records)
    largest,dot=max(records)
    assert 2*largest<=mass
    return Q(max(0,2*dot-derivative),mass) if 2*largest==mass else Q(0)


def multipair_words(m,basis,margins):
    """Group physical error words for two surviving logical pairs."""
    n=2*m+1
    phases=[0,basis[0],basis[1],basis[0]^basis[1]]
    hist=defaultdict(lambda:[[0]*4 for _ in range(4)])
    for e,z in product(range(1<<n),repeat=2):
        y=sum((((e>>(2*i))&7).bit_count()%2)<<i for i in range(m))
        vertices=sum(((e>>(2*j))&1)<<j for j in range(m+1))
        bits=sum(((w&vertices).bit_count()%2)<<i for i,w in enumerate(basis))
        phase=0
        for j in range(m+1):
            word=(1<<(2*j))|(0 if j==0 else 1<<(2*j-1))|(0 if j==m else 1<<(2*j+1))
            phase|=((z&word).bit_count()%2)<<j
        p0=min(phase^l for l in phases)
        L=phases.index(phase^p0)
        mass=1
        for j,u in enumerate(margins):
            mass*=20-u if ((e|z)>>j)&1 else 3*(20+u)
        hist[y,p0][L][bits]+=mass
    return hist


def multi_checks():
    import numpy as np
    from verify_cycle_checks import relative
    tested=0
    for m,basis in [(2,[1,6]),(3,[2,13])]:
        n=2*m+1
        normalizer=120**n
        real=multipair_words(m,basis,[1]*n)
        ref=multipair_words(m,basis,[0]*n)
        hybrid=multipair_words(m,basis,[0,0,0]+[1]*(n-3))
        spent=0.
        for key in real:
            mass=sum(map(sum,real[key]))
            p=np.array(real[key],dtype=float)/mass
            q=np.array(ref[key],dtype=float)
            q/=q.sum()
            m0=np.array(hybrid[key],dtype=float)
            m0/=m0.sum()
            def low(a):
                return a[:,:2]+a[:,2:]
            lp,lq,lm=low(p),low(q),low(m0)
            flat=np.tile(lp/2,(1,2))
            cmp=np.zeros_like(p)
            lowcost=0.
            for hi in range(2):
                sl=slice(2*hi,2*hi+2)
                ph=lp[sl].sum()
                P=lp[sl].ravel()/ph
                Q0=lq[sl].ravel()/lq[sl].sum()
                M=lm[sl].ravel()/lm[sl].sum()
                assert max(Q0)<=.5+1e-13
                tmp=ph*Q0.reshape(2,2)/2
                cmp[sl]=np.tile(tmp,(1,2))
                lowcost+=ph*relative(P,Q0)
                spent+=mass/normalizer*ph*relative(P,M)
            assert abs(relative(p.ravel(),cmp.ravel())-relative(p.ravel(),flat.ravel())-lowcost)<2e-12
            tested+=1
        raw=relative([.525,.475],[.5,.5])
        assert spent<=3*raw+1e-12
    print(f"{tested} two-pair records verify separability after reading the high phase, the divergence decomposition, and the hybrid cost.")


def verify():
    examples=0
    for m in (1,2,3):
        for ell in sorted({1,1<<(m//2),((1<<(m+1))-1),1|(1<<m)}):
            direct=physical(m,ell)
            assert sum(sum(a for a,_ in v) for v in direct.values())==6**(2*m+1)
            for (y,p0),val in direct.items():
                assert val==transfer(m,y,p0,ell)
                tangent(val)
                examples+=1
    print(f"{examples} complete phase and bit records reproduced by the transfer matrices and independent physical-word enumeration.")
    for m in (4,8,16,32,64):
        ex=transfer(m,0,0,1<<(m//2))
        adv=tangent(ex)
        prob=Q(sum(w for w,_ in ex),6**(2*m+1))
        print(f"All matched, {m} triples, single interior vertex: probability {float(prob):.10g}, advantage derivative {float(adv):.10f}.")
    assert abs(float(adv)-(9+6*5**.5)/11)<1e-10
    multi_checks()


if __name__=="__main__":
    verify()
