"""Finite physical and classical checks for Cycles and weak Bell-pair distillation.

Run with Python 3.10 or later and NumPy. The two chain decoders use integer
Pauli-word weights. Relative entropy is measured in nats.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import log, sqrt

import numpy as np


def span(rows):
    words = {0}
    for row in rows:
        words.update({word ^ row for word in words})
    return sorted(words)


def signs(word, rows):
    return tuple((word & row).bit_count() % 2 for row in rows)


def kernel(n, rows):
    return [word for word in range(1 << n) if not any(signs(word, rows))]


def relative(a, b):
    a, b = np.asarray(a), np.asarray(b)
    keep = a > 0
    assert np.all(b[keep] > 0)
    return float(np.sum(a[keep]*np.log(a[keep]/b[keep])))


def bit_div(a, b):
    return relative([(1+a)/2, (1-a)/2], [(1+b)/2, (1-b)/2])


def phase_cosets(n, rows, error, bias):
    rowspace = span(rows)
    out = defaultdict(float)
    for w in range(1 << n):
        val = 1.
        for j in range(n):
            a = 0. if error & (1 << j) else bias
            val *= (1+(-1 if w & (1 << j) else 1)*a)/2
        out[min(w ^ row for row in rowspace)] += val
    return list(out.values())


def occupied_support(code, mask):
    used = 0
    for word in code:
        if not word & ~mask:
            used |= word
    return used


def binomial_mask(n, mask, prob):
    return prob**mask.bit_count()*(1-prob)**(n-mask.bit_count())


def local_state(x, boundary):
    s, p, c = (2+x)/3, (1-x)/3, (1+2*x)/3
    q = np.diag([s,p,p,s])/2
    q[0,3] = q[3,0] = (p if boundary else c)/2
    return q


def physical_product(x, n, boundary):
    w = np.ones((1,1))
    for _ in range(n):
        w = np.kron(w,local_state(x,boundary))
    axes = list(range(0,2*n,2))+list(range(1,2*n,2))
    axes += [2*n+a for a in axes]
    return w.reshape((2,)*(4*n)).transpose(axes).reshape(4**n,4**n)


def joint_div(rho, sigma):
    a, U = np.linalg.eigh(rho)
    b, V = np.linalg.eigh(sigma)
    assert min(a)>0 and min(b)>0
    return float(a@np.log(a) - np.diag(V.T@rho@V)@np.log(b))


def physical_records(n, choose, x):
    words = range(1 << n)
    blocks = defaultdict(list)
    for a,b in product(words,repeat=2):
        rows=choose(a,b)
        blocks[(rows,signs(a,rows),signs(b,rows))].append((a<<n)|b)
    real=physical_product(x,n,False)
    ref=physical_product(x,n,True)
    out=0.
    for indices in blocks.values():
        sl=np.ix_(indices,indices)
        out+=joint_div(real[sl],ref[sl])
    return out


def spectral_records(n, choose, x, retain):
    p,s,c=(1-x)/3,(2+x)/3,(1+2*x)/3
    h,r=c/s,p/s
    assert h*h<retain<1
    dist=bound=0.
    trees=Counter()
    for a,e in product(range(1<<n),repeat=2):
        trees[(e,choose(a,a^e))]+=1
    for (e,rows),mult in trees.items():
        weight=mult*binomial_mask(n,e,p)/2**n
        actual=phase_cosets(n,rows,e,h)
        reference=phase_cosets(n,rows,e,r)
        dist+=weight*relative(actual,reference)
        code=kernel(n,rows)
        for mask in range(1<<n):
            active=occupied_support(code, mask & ~e).bit_count()
            bound+=weight*binomial_mask(n,mask,retain)*active
    return dist,bound*bit_div(h/sqrt(retain),r/sqrt(retain))


def verify_spectra():
    designs=[
        (2,lambda a,b:()),
        (3,lambda a,b:(3,6)),
        (3,lambda a,b:(7,)),
        (4,lambda a,b:(7,14)),
        (4,lambda a,b:(3,12,9)),
        (4,lambda a,b:(7,14) if ((a^b)&7).bit_count()%2 else (7,3)),
        (4,lambda a,b:(3,14) if (a&3).bit_count()%2 else (3,12))]
    count=0
    for n,choose in designs:
        for x in (.01,.075):
            exact=physical_records(n,choose,x)
            val,maximum=spectral_records(n,choose,x,.53)
            assert abs(exact-val)<4e-13
            assert 0<=val<=maximum+2e-13
            count+=1
    print(f"{count} full physical matrix relative entropies agree with the spectral law and erasure bound, including adaptive checks.")


def verify_tensor_comparison():
    rng=np.random.default_rng(20261202)
    for _ in range(25):
        a,b=rng.dirichlet(np.arange(1,9),size=2)
        t=rng.uniform(.3,.9)
        bit=np.array([[1+t,1-t],[1-t,1+t]])/2
        noise=np.kron(np.kron(bit,bit),bit)
        after=relative(noise@a,noise@b)
        revealed=0.
        for mask in range(8):
            P,Q0=np.zeros(8),np.zeros(8)
            for w in range(8):
                P[w&mask]+=a[w]
                Q0[w&mask]+=b[w]
            revealed+=binomial_mask(3,mask,t*t)*relative(P,Q0)
        assert after<=revealed+1e-14
    print("25 tensor comparisons for correlated distributions and binary erasure observations.")


def graph_checks(edges):
    nodes=sorted({u for edge in edges for u in edge})
    return tuple(sum(1<<j for j,e in enumerate(edges) if v in e) for v in nodes)


def has_alternative_path(edges, mask, j):
    start,goal=edges[j]
    found={start}
    pending=[start]
    while pending:
        node=pending.pop()
        for i,(u,v) in enumerate(edges):
            if i==j or not mask & (1<<i):
                continue
            nxt=v if node==u else u if node==v else None
            if nxt is None or nxt in found:
                continue
            if nxt==goal:
                return True
            found.add(nxt)
            pending.append(nxt)
    return False


def verify_graphs():
    graphs=[list(combinations(range(3),2)),list(combinations(range(4),2)),
            [(j,j^(1<<i)) for j in range(8) for i in range(3) if not j&(1<<i)]]
    total=0
    for edges in graphs:
        n=len(edges)
        code=kernel(n,graph_checks(edges))
        expected=Q(0)
        for mask in range(1<<n):
            wanted=sum(1<<j for j in range(n) if mask&(1<<j) and has_alternative_path(edges,mask,j))
            assert occupied_support(code,mask)==wanted
            expected+=binomial_mask(n,mask,Q(1,4))*wanted.bit_count()
        print(f"Graph with {n} edges, mean fraction on an open cycle at 1/4: {expected/n}.")
        total+=1<<n
    print(f"{total} percolation configurations checked both by binary codewords and graph connectivity.")


def check_single_cycles():
    for ell in range(2,8):
        rows=tuple((1<<i)|(1<<((i+1)%ell)) for i in range(ell))
        x=.045
        s,p,c=(2+x)/3,(1-x)/3,(1+2*x)/3
        # Only the missing-bit-error pattern has a nonuniform phase parity.
        for e in range(1<<ell):
            phys=phase_cosets(ell,rows,e,c/s)
            comp=phase_cosets(ell,rows,e,p/s)
            assert abs(relative(phys,comp)-(0 if e else bit_div((c/s)**ell,(p/s)**ell)))<1e-13
        g=(c**ell-p**ell)/(s**ell+p**ell)
        resource=(s**ell+p**ell)*bit_div(g,0)
        spectral=s**ell*bit_div((c/s)**ell,(p/s)**ell)
        assert 0<resource<=spectral
    print("Six single-cycle spectra, Bell advantages and relative-entropy comparisons.")


def tight_chain(n):
    x=Q(1,10)
    s,p,c=(2+x)/3,(1-x)/3,(1+2*x)/3
    rows=tuple(7<<i for i in range(n-2))
    residues=[sum(1<<i for i in range(j,n,3)) for j in range(3)]
    allbits=(1<<n)-1
    decoder={}
    for e in range(1<<n):
        nonconstant=[j for j,m in enumerate(residues) if (e&m) not in (0,m)]
        decision=nonconstant[0] if len(nonconstant)==1 else None
        label=signs(e,rows)
        assert label not in decoder or decoder[label]==decision
        decoder[label]=decision
    success=score=0
    for e,z in product(range(1<<n),repeat=2):
        j=decoder[signs(e,rows)]
        if j is None:
            continue
        kept=allbits^residues[j]
        if e&kept not in (0,kept):
            continue
        w=(e|z).bit_count()
        mass=11**(n-w)*3**w
        top=not e&kept and not (z&kept).bit_count()%2
        success+=mass
        score+=mass*(1 if top else -1)
    ok=weighted=Q(0)
    for m in residues:
        k=m.bit_count()
        ok+=(1-s**k-p**k)*(s**(n-k)+p**(n-k))
        weighted+=(1-s**k-p**k)*(c**(n-k)-p**(n-k))
    assert Q(success,20**n)==ok and Q(score,20**n)==weighted
    print(f"Tight chain of {n} sites: {4**n} physical words, success {float(ok):.8f}, weighted advantage {float(weighted):.8f}.")


def loose_chain():
    n=9
    # Vertex sites are the even positions; the private leaves lie between them.
    groups=(0b111<<1,0b111<<5)
    histogram=Counter()
    for e,z in product(range(1<<n),repeat=2):
        outcomes=[]
        for g in groups:
            a=e&g
            outcomes.append(4 if a not in (0,g) else 2*int(a==g)+(z&g).bit_count()%2)
        w=(e|z).bit_count()
        histogram[tuple(outcomes)]+=11**(n-w)*3**w
    s,p,c=Q(7,10),Q(3,10),Q(4,10)
    single=[(s**3+c**3)/2,(s**3-c**3)/2,p**3/2,p**3/2,1-s**3-p**3]
    for i,j in product(range(5),repeat=2):
        assert Q(histogram[i,j],20**n)==single[i]*single[j]
    assert 2*single[0]/(s**3+p**3)-1==Q(1,10)
    print("Loose nine-site chain: all 262144 physical Pauli words give independent outcomes and recover the original Bell fidelity exactly.")


def main():
    verify_spectra()
    verify_tensor_comparison()
    verify_graphs()
    check_single_cycles()
    for n in (6,7,8):
        tight_chain(n)
    loose_chain()


if __name__=="__main__":
    main()
