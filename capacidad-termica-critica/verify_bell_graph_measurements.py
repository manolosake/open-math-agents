"""Finite checks for local Bell label measurements on graphs. Requires NumPy."""
from fractions import Fraction as Q
from itertools import product
from math import floor, isqrt, log2
import argparse

import numpy as np


def walsh(values):
    values = values.copy()
    step = 1
    while step < len(values):
        rows = values.reshape(-1, 2*step)
        left = rows[:, :step].copy()
        rows[:, :step] += rows[:, step:]
        rows[:, step:] = left-rows[:, step:]
        step *= 2
    return values


def masks_for_graph(n, edges):
    """Return the Pauli support of each graph stabilizer."""
    words = np.arange(1 << n, dtype=np.uint32)
    adjacent = np.zeros_like(words)
    for i, j in edges:
        adjacent ^= ((words >> j) & 1) << i
        adjacent ^= ((words >> i) & 1) << j
    return words | adjacent


def exact_scores(n, masks, y, threshold, site=0):
    """Compute joint surplus for each syndrome with a common positive integer denominator."""
    f, eta = (1+y)/2, (1+2*y)/3
    weights = np.bitwise_count(masks)
    active = (masks >> site) & 1
    powers = [eta.numerator**j*eta.denominator**(n-j) for j in range(n+1)]
    aa = f.numerator*threshold.denominator
    bb = threshold.numerator*f.denominator
    table = [[aa*powers[max(0,j-bit)]-bb*powers[j] for j in range(n+1)] for bit in (0,1)]
    # Signed fixed-base limbs keep each Walsh transform inside the int64 range.
    # After carrying, the few required object-array operations are exact integers.
    base = 2**31
    largest = max(abs(x) for row in table for x in row)
    limbs = (largest.bit_length()+30)//31
    assert n < 30
    totals = None
    for k in reversed(range(limbs)):
        limb = np.array([[((abs(x) >> (31*k)) % base) * (1 if x >= 0 else -1)
                          for x in row] for row in table],dtype=np.int64)
        partial = walsh(limb[active,weights])
        totals = partial.astype(object) if totals is None else totals*base+partial
    denominator = 2**n*f.denominator*threshold.denominator*eta.denominator**n
    return totals, denominator


def details(n, masks, y, threshold):
    scores, den = exact_scores(n,masks,y,threshold)
    # Recompute the syndrome law separately, including every unreported position.
    eta = (1+2*y)/3
    powers = np.array([eta.numerator**j*eta.denominator**(n-j) for j in range(n+1)],dtype=object)
    masses = walsh(powers[np.bitwise_count(masks)])
    norm = 2**n*eta.denominator**n
    assert np.all(masses>0) and sum(masses)==norm
    winners = scores>0
    rate = Q(sum(masses[winners]),norm)
    surplus = Q(sum(scores[winners]),den)
    precision = threshold+surplus/rate if rate else Q(0)
    approx = np.asarray(scores,dtype=float)/np.asarray(masses,dtype=float)
    j = int(np.argmax(approx))
    assert np.all(scores*masses[j]<=scores[j]*masses)
    maximum = threshold+Q(scores[j]*norm,den*masses[j])
    return rate, precision, surplus, maximum


def circulant_supports(n):
    words = np.arange(1 << n,dtype=np.uint32)
    def rotate(k):
        return ((words<<k)&((1<<n)-1))|(words>>(n-k))
    shifts = [rotate(k)^rotate(n-k) if 2*k != n else rotate(k) for k in range(1,n//2+1)]
    for selection in range(1 << len(shifts)):
        chosen = tuple(k+1 for k in range(len(shifts)) if (selection>>k)&1)
        adjacent = np.zeros_like(words)
        for k in chosen:
            adjacent ^= shifts[k-1]
        yield chosen, words | adjacent


def optical_rate(rate, precision, y):
    """Charge two optical modes per preparation, all raw sites, and all recurrence failures."""
    if not rate:
        return None
    f = (1+y)/2
    q = 2*y
    z = (y+q/2)/(1-q)
    marker_rate = q*rate*(precision/(4*f)+3*(1-precision)/(4*(1-f)))
    fidelity = float(precision*(1-f)/(precision*(1-f)+3*f*(1-precision)))
    if fidelity <= .5:
        return None
    t = float((1-z)/(1+2*z))**.5
    optical = (1+2*t*t)/(2*(1+t)**4)
    success = 1.
    best = (0.,0)
    F = fidelity
    for rounds in range(35):
        err = (1-F)/3
        if err < 1e-12:
            break
        hashing = max(0.,1+F*log2(F)+3*err*log2(err))
        value = optical*float(marker_rate)*success*hashing
        if value>best[0]:
            best = (value,rounds)
        passed = (F+err)**2+4*err**2
        success *= passed/2
        F = (F**2+err**2)/passed
    return t,float(marker_rate),fidelity,best


def distinguished_recurrence(n,edges,y,root=0):
    """One public uniform challenge, n-1 weak probes and a separate decoder for each syndrome."""
    masks=masks_for_graph(n,edges)
    eta=(1+2*y)/3
    active=(masks>>root)&1
    powers=np.array([eta.numerator**j*eta.denominator**(n-j) for j in range(n+1)],dtype=object)
    zero=walsh(powers[np.bitwise_count(masks)-active])
    norm=2**n*eta.denominator**n
    assert sum(zero)==norm
    neighbors=0
    for u,v in edges:
        if u==root: neighbors ^= 1<<v
        if v==root: neighbors ^= 1<<u
    shifts=(0,1<<root,neighbors,(1<<root)^neighbors)
    profiles={}
    for s in range(1<<n):
        masses=sorted((zero[s^shift] for shift in shifts),reverse=True)
        total=sum(masses)
        if 2*masses[0] <= total:
            continue
        key=tuple(Q(v,total) for v in masses)
        profiles[key]=profiles.get(key,Q(0))+Q(total,4*norm)
    credit=0.
    witness=(0.,None)
    for profile,frequency in profiles.items():
        row=list(map(float,profile))
        accepted=1.
        best=(0.,0)
        for rounds in range(24):
            hashing=1+sum(v*log2(v) for v in row if v>0)
            if accepted*hashing>best[0]:
                best=(accepted*hashing,rounds)
            a,c,d,b=sorted(row,reverse=True)
            p=(a+b)**2+(c+d)**2
            row=[(a*a+b*b)/p,2*a*b/p,(c*c+d*d)/p,2*c*d/p]
            accepted*=p/2
        gain=float(frequency)*best[0]
        credit+=gain
        if gain>witness[0]:
            witness=(gain,(frequency,profile,best[1]))
    t=float((1-y)/(1+2*y))**.5
    optical=(1+2*t*t)/(2*(1+t)**4)
    return t,credit*optical/(n-1),witness


def certified_eight_site_rate(y,rounds):
    """Return an exact rational lower rate from the four specified Möbius-ladder outcomes."""
    a=(1+2*y)/3
    p=(1+21*a**4+42*a**6)/64
    ideal=(1+21*a**3+21*a**4+126*a**5+42*a**6+45*a**7)/256
    F=ideal/p
    row=[F]+[(1-F)/3]*3
    retained=p
    for _ in range(rounds):
        x,z,w,v=sorted(row,reverse=True)
        passed=(x+v)**2+(z+w)**2
        row=[(x*x+v*v)/passed,2*x*v/passed,(z*z+w*w)/passed,2*z*w/passed]
        retained*=passed/2
    hashing=Q(1)
    for entry in row:
        # Certify m/256 <= log2(entry) by integer powers. The float supplies a trial integer only.
        m=floor(256*log2(float(entry)))
        numerator,denominator=entry.numerator**256,entry.denominator**256
        while (numerator<<(-m))<denominator:
            m-=1
        assert m<=0 and (numerator<<(-m))>=denominator
        hashing+=entry*Q(m,256)
    assert hashing>0
    t2=(1-y)/(1+2*y)
    unit=2**40
    hi=Q(isqrt((t2.numerator*unit*unit)//t2.denominator)+1,unit)
    assert hi*hi>=t2
    optical=(1+2*t2)/(2*(1+hi)**4)
    return p,F,optical*retained*hashing/7


def graphs16():
    n = 16
    threshold = Q(4,5)
    ys = (Q(1,50),Q(1,20))
    champions = {y:(-1,[]) for y in ys}
    for steps,masks in circulant_supports(n):
        for y in ys:
            scores, den = exact_scores(n,masks,y,threshold)
            credit = sum(scores[scores>0])
            highest, selected = champions[y]
            if credit > highest:
                champions[y] = (credit,[steps])
            elif credit == highest:
                selected.append(steps)
    for y,(_,winners) in champions.items():
        selected,masks = next((s,m) for s,m in circulant_supports(n) if s==winners[0])
        stats = details(n,masks,y,threshold)
        print("Circulant maximum",float(y),"ties",len(winners),"first",selected,
              "rate, precision, surplus, max",*(f"{float(x):.12g}" for x in stats))
        print("Physical marker protocol",optical_rate(stats[0],stats[1],y))
    for name,gens in [("cube",(1,2,4,8)),("folded",(1,2,4,8,15))]:
        edges={(min(i,i^k),max(i,i^k)) for i in range(n) for k in gens}
        masks=masks_for_graph(n,edges)
        for y in ys:
            print(name,float(y),*(f"{float(x):.12g}" for x in details(n,masks,y,threshold)))
    edges=sorted({tuple(sorted((i,(i+k)%8))) for i in range(8) for k in (1,4)})
    for y in (Q(1,50),Q(1,20)):
        t,credit,witness=distinguished_recurrence(8,edges,y)
        print("Eight-site distinguished test",float(y),"noise",t,"rate",credit,"witness",witness)


def direct_pauli_words(n, edges, y, threshold):
    masks=masks_for_graph(n,edges)
    f=(1+y)/2
    masses=[Q(0)]*2**n
    hits=[Q(0)]*2**n
    for e in product(range(4),repeat=n):
        a=[label&1 for label in e]
        syndrome=sum((label>>1)<<i for i,label in enumerate(e))
        for i,j in edges:
            syndrome ^= (a[i]<<j)|(a[j]<<i)
        prob=f**e.count(0)*((1-f)/3)**(n-e.count(0))
        masses[syndrome]+=prob
        if e[0]==0:
            hits[syndrome]+=prob
    scores,den=exact_scores(n,masks,y,threshold)
    assert all(Q(k,den)==c-threshold*m for k,c,m in zip(scores,hits,masses))


def reached(n,edges,root,flags):
    adj=[set() for _ in range(n)]
    for i,j in edges:
        adj[i].add(j)
        adj[j].add(i)
    usable={i for i,f in enumerate(flags) if f!="reset"}|{root}
    todo=[root]
    seen={root}
    while todo:
        i=todo.pop()
        if flags[i]=="upgrade":
            return True
        for j in (adj[i]&usable)-seen:
            seen.add(j)
            todo.append(j)
    return False


def weighted_graph_checks():
    rng=np.random.default_rng(7193)
    records=0
    for edges in [[(0,1),(1,2),(2,3)],[(0,1),(0,2),(0,3)],[(0,1),(1,2),(2,3),(0,3)]]:
        n=4
        words=np.arange(2**n)
        for repeat in range(3):
            amplitudes=np.ones(2**n,dtype=complex)
            for i in range(n):
                plus=rng.uniform(.15,.85)
                amplitudes*=np.where((words>>i)&1,np.sqrt(plus),np.sqrt(1-plus))
            for i,j in edges:
                amplitudes*=np.exp(1j*rng.uniform(.2,5.9)*((words>>i)&(words>>j)&1))
            probe=amplitudes.conj()
            bob_vectors=[probe]
            for _ in range(4):
                v=rng.normal(size=2**n)+1j*rng.normal(size=2**n)
                bob_vectors.append(v/np.linalg.norm(v))
            labels=np.array(list(product(range(4),repeat=n)))
            word_likelihood=[]
            for e in labels:
                x=sum((v&1)<<i for i,v in enumerate(e))
                z=sum((v>>1)<<i for i,v in enumerate(e))
                sign=1.-2*(np.bitwise_count((words&z).astype(np.uint32))%2)
                state=(probe*sign)[words^x]
                word_likelihood.append([abs(np.vdot(b,state))**2 for b in bob_vectors])
            likelihood=np.array(word_likelihood)
            for y in (0.,.03,.17):
                f=(1+y)/2
                qstar=3*f/(1+2*f)
                prior=np.where(labels==0,f,(1-f)/3)
                law=prior.prod(axis=1)
                expected=law@likelihood
                for i in (0,1,2):
                    safe=np.zeros_like(expected)
                    safe_correct=np.zeros_like(expected)
                    total=np.zeros_like(expected)
                    for other in product(("upgrade","pass","reset"),repeat=n-1):
                        flags=list(other)
                        flags.insert(i,"root")
                        states=prior[:,i].copy()
                        for j,flag in enumerate(flags):
                            if flag in ("upgrade","pass"):
                                states*=((y if flag=="upgrade" else (1-y)/3)*(labels[:,j]==0))
                            elif flag=="reset":
                                states*=(1-y)/6
                        pred=states@likelihood
                        total+=pred
                        if not reached(n,edges,i,flags):
                            safe+=pred
                            safe_correct+=(states*(labels[:,i]==0))@likelihood
                    assert max(abs(total-expected))<2e-14
                    assert np.all(safe_correct<=qstar*safe+2e-13)
                    records+=len(expected)
    return records


def twin_checks():
    for k in (2,3,4,5,6,7,8):
        edges=[(i,k+j) for i in range(k) for j in range(k)]
        masks=masks_for_graph(2*k,edges)
        for y in (Q(0),Q(1,50),Q(1,20)):
            q0=3*(1+y)/(4+2*y)
            s=2*q0-1
            highest=details(2*k,masks,y,Q(4,5))[3]
            assert highest<=q0*(1+s**(k-1))/(1+s**k)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--survey",action="store_true",help="scan all 256 sixteen-site circulant layouts at two margins")
    args=parser.parse_args()
    for n,edges in [(3,[(0,1),(1,2)]),(4,[(0,1),(1,2),(2,3),(0,3)]),(5,[(0,1),(0,2),(0,3),(3,4)])]:
        for y in (Q(0),Q(1,50),Q(1,20)):
            direct_pauli_words(n,edges,y,Q(4,5))
    print("Nine exact independent physical Pauli enumerations")
    print(weighted_graph_checks(),"conditional non-Clifford graph records checked")
    twin_checks()
    print("Twenty-one exact complete bipartite layouts and margins checked")
    for y,rounds in ((Q(1,50),8),(Q(1,20),6)):
        p,F,bound=certified_eight_site_rate(y,rounds)
        print(f"Certified eight-site witness y={float(y):g} p={float(p):.10f} "
              f"F={float(F):.10f} optical rate >= {float(bound):.10g}")
    if args.survey:
        graphs16()
