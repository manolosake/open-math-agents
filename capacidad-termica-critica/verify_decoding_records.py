"""Exact checks of the stabilizer-record and hidden Pauli axis formulas."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, erf, erfc, prod, sqrt
from random import Random


def span(rows):
    words = [0]
    for row in rows:
        words += [w ^ row for w in words]
    return words


def bracket(n, a, b):
    mask = (1 << n) - 1
    return (((a & mask) & (b >> n)) ^ ((b & mask) & (a >> n))).bit_count() % 2


def weight(n, word):
    return ((word | (word >> n)) & ((1 << n) - 1)).bit_count()


def coordinate(n, axes, word):
    return sum(bracket(n, a, word) << j for j, a in enumerate(axes))


def logical_axes(n, rows):
    symbols = [w for w in range(1, 4**n) if coordinate(n, rows, w) == 0]
    return next((a, b) for a in symbols for b in symbols if bracket(n, a, b))


def random_code(n, rank, rng):
    rows = []
    for _ in range(rank):
        old = set(span(rows))
        choices = [w for w in range(1, 4**n)
                   if w not in old and coordinate(n, rows, w) == 0]
        rows.append(rng.choice(choices))
    return rows


def majority(w, good, bad):
    return Fraction(sum(comb(w, j) * good**(w-j) * bad**j *
                        ((2*j < w) - (2*j > w)) for j in range(w+1)),
                    (good+bad)**w)


def raw_masses(n, rows, good, bad):
    axes = list(rows) + list(logical_axes(n, rows))
    counts = Counter()
    for word in range(4**n):
        k = weight(n, word)
        counts[coordinate(n, axes, word)] += (3*good)**(n-k) * bad**k
    return counts


def check_code(n, rows, good, bad):
    rank = len(rows)
    axes = list(rows) + list(logical_axes(n, rows))
    syndrome_mask = (1 << rank) - 1
    stabilizer = set(span(rows))
    raw = raw_masses(n, rows, good, bad)
    direct, assisted, physical = Counter(), 0, 0
    counted = good_cases = 0
    qhist = Counter()
    for colors in product((1, 2, 3), repeat=n):
        local = [((c & 1) << i) | ((c >> 1) << (n+i)) for i, c in enumerate(colors)]
        errors = span(local)
        intersection = stabilizer.intersection(errors)
        table = defaultdict(Counter)
        for flips, word in enumerate(errors):
            k = flips.bit_count()
            value = good**(n-k) * bad**k
            label = coordinate(n, axes, word)
            direct[label] += value
            table[label & syndrome_mask][label >> rank] += value
        assert all(len(pair) == 2 for pair in table.values())
        if len(intersection) == 1:
            undetected = [b for b in range(1, 2**n) if coordinate(n, rows, errors[b]) == 0]
            assert len(undetected) == 1
            w = undetected[0].bit_count()
            bias = sum(max(v.values()) - min(v.values()) for v in table.values())
            assert bias == (good+bad)**n * majority(w, good, bad)
            assisted += bias
            good_cases += 1
            qhist[w] += 1
        counted += 1
    assert raw == direct
    normal = (3*(good+bad))**n
    lam = Fraction(3*good-bad, 3*(good+bad))
    spectra = span(axes)
    for record in range(1 << (n+1)):
        transformed = sum((-1)**((record & j).bit_count()) *
                          lam**weight(n, p) for j, p in enumerate(spectra))
        assert transformed / (1 << (n+1)) == Fraction(raw[record], normal)
    squared = Fraction(0)
    for s in range(1 << rank):
        row = [raw[s | j << rank] for j in range(4)]
        physical += max(0, 2*max(row) - sum(row))
        squared += sum((Fraction(v,normal)-Fraction(sum(row),4*normal))**2 for v in row)
    kernel = sum(lam**(2*weight(n,p)) for p in spectra if p not in stabilizer)
    assert squared*(1 << (n+1)) == kernel
    return good_cases, qhist, Fraction(assisted,4*normal), Fraction(physical,normal)


def exhaustive_geometry():
    n = 3
    planes = {tuple(sorted((a,b,a^b))) for a,b in combinations(range(1,4**n),2)
              if not bracket(n,a,b)}
    axes = [1 << i for i in range(n)]
    lagrangian = span(axes)
    good = 0
    hist = Counter()
    for a,b,_ in planes:
        if set((a,b,a^b)).isdisjoint(lagrangian):
            candidates = [w for w in lagrangian if w and coordinate(n,[a,b],w)==0]
            assert len(candidates)==1
            hist[candidates[0]]+=1
            good+=1
    assert Fraction(good,len(planes)) == prod(Fraction(2**j,2**j+1) for j in range(2,n+1))
    assert len(hist)==2**n-1 and len(set(hist.values()))==1
    return len(planes),good


def check_hints():
    """For a code-dependent early message and one query, check the signed Fourier budget."""
    n,rows=3,[3,24]
    rank=len(rows)
    basis=rows+list(logical_axes(n,rows))
    worlds=list(product((1,2,3),repeat=n))
    joint=Counter()
    baseline=Counter()
    for c in worlds:
        local=[((a&1)<<i)|((a>>1)<<(n+i)) for i,a in enumerate(c)]
        for query in (0,1):
            reply=(sum(c[::2])%2 if query else (c[0]==c[1]))
            baseline[query,int(reply)]+=Fraction(1,len(worlds))
        for flips,w in enumerate(span(local)):
            index=coordinate(n,basis,w)
            s=index&3
            query=s.bit_count()%2
            reply=(sum(c[::2])%2 if query else (c[0]==c[1]))
            f=flips.bit_count()
            joint[index,int(reply)]+=Fraction(3**(n-f)*2**f,15**n)
    difference=sum(abs(joint[i,m]-baseline[(i&3).bit_count()%2,m]/16)
                   for i,m in product(range(16),range(2)))
    lam=Fraction(7,15)
    xi=sum(lam**(2*weight(n,p)) for p in span(basis) if p)
    assert difference**2 <= 4*xi
    negativity_norm=0
    for s,m in product(range(4),range(2)):
        p=[joint[s+(j<<2),m] for j in range(4)]
        negativity_norm+=sum(abs(sum(p)/2-v) for v in p)
    assert negativity_norm**2 <= 2*(1+xi)
    unflagged=raw_masses(n,rows,3,2)
    assert all(sum(joint[i,m] for m in range(2))==Fraction(unflagged[i],15**n)
               for i in range(16))
    return difference/2


def guided_last_check(n, prefix, good, bad):
    """Choose the last physical check from the public prefix record alone."""
    past = set(span(prefix))
    representatives = []
    for a in range(1,4**n):
        if a in past or coordinate(n,prefix,a) or min(a^s for s in past)!=a:
            continue
        representatives.append(a)
    assert len(representatives)==15
    per_check=[]
    for a in representatives:
        rows=prefix+[a]
        raw=raw_masses(n,rows,good,bad)
        totals=[]
        for s in range(1<<len(prefix)):
            score=0
            for t in range(2):
                r=s+(t<<len(prefix))
                p=[raw[r+(j<<len(rows))] for j in range(4)]
                score+=max(0, 2*max(p)-sum(p))
            totals.append(score)
        per_check.append(totals)
    fixed=max(sum(row) for row in per_check)
    guided=sum(max(row[i] for row in per_check) for i in range(len(per_check[0])))
    den=(3*(good+bad))**n
    return Fraction(fixed,den),Fraction(guided,den)


def tangent_scores(n,prefix):
    past=set(span(prefix))
    library=[]
    for a in range(1,4**n):
        if a in past or coordinate(n,prefix,a) or min(a^p for p in past)!=a:
            continue
        rows=prefix+[a]
        basis=rows+list(logical_axes(n,rows))
        mass=Counter()
        slope=Counter()
        for word in range(4**n):
            k=weight(n,word)
            label=coordinate(n,basis,word)
            w=3**(n-k)
            mass[label]+=w
            slope[label]+=(n-2*k)*w
        by_prefix=[]
        for s in range(1<<len(prefix)):
            v=0
            for t in range(2):
                indices=[s+(t<<len(prefix))+(i<<len(rows)) for i in range(4)]
                lead,derivative=max((mass[i],slope[i]) for i in indices)
                assert 2*lead<=sum(mass[i] for i in indices)
                if 2*lead==sum(mass[i] for i in indices):
                    v+=max(0,2*derivative-sum(slope[i] for i in indices))
            by_prefix.append(v)
        library.append(by_prefix)
    den=6**n
    return (Fraction(max(map(sum,library)),den),
            Fraction(sum(max(col) for col in zip(*library)),den))


def physical_projection():
    import numpy as np
    from functools import reduce
    n=3
    basis=[3,24]
    observables=basis+list(logical_axes(n,basis))
    one=[np.eye(2),np.array([[0,1],[1,0]]),np.diag([1,-1]),np.array([[0,-1j],[1j,0]])]
    def pauli(w):
        factors=[one[((w>>i)&1)+2*((w>>(n+i))&1)] for i in reversed(range(n))]
        return reduce(np.kron,factors)
    local=[pauli(w) for w in observables]
    eye=np.eye(2**n)
    eq=np.eye(4**n)
    phi=np.array([1.,0,0,1])/np.sqrt(2)
    bell=np.outer(phi,phi)
    W=0.6*bell+0.4*(np.eye(4)-bell)/3
    source=reduce(np.kron,[W]*n).reshape((2,)*(4*n))
    new=[2*i for i in range(n)]+[2*i+1 for i in range(n)]
    source=source.transpose(new+[2*n+i for i in new]).reshape((4**n,4**n))
    def projector(s):
        return reduce(np.matmul,[(eye+(-1)**((s>>i)&1)*g)/2 for i,g in enumerate(local[:2])])
    tests=[np.kron(g.conj(),g) for g in local[2:]]
    word=raw_masses(n,basis,3,2)
    checked=0
    for a,b,l in product(range(4),repeat=3):
        event=np.kron(projector(a).conj(),projector(b))
        for i,test in enumerate(tests):
            event=event@((eq+(-1)**((l>>i)&1)*test)/2)
        prob=np.trace(event@source).real
        assert abs(prob-word[(a^b)+(l<<2)]/(4*15**n))<1e-13
        checked+=1
    return checked


def check_small_error_conversion():
    cases=0
    for x,v in product((Fraction(1,16),Fraction(1,32),Fraction(1,80)),
                       (Fraction(0),Fraction(1,64),Fraction(1,8),Fraction(1,4))):
        z=x+v
        a,b=(1+x)/2,v/2
        c=(1-x-v)/4
        masses=[a,b,c,c]
        r=(1-z)/(1+z)
        d=(1+x-v)/(1+z)
        yield_fraction=Fraction(1)
        L=1
        while L*z<1:
            a,b,c,e=masses
            branch=[a*a+b*b,2*a*b,c*c+e*e,2*c*e]
            pass_prob=sum(branch)
            yield_fraction*=pass_prob/2
            masses=[w/pass_prob for w in branch]
            L*=2
        final_z=(1-r**L)/(1+r**L)
        assert 2*masses[0]-1==(d**L-r**L)/(1+r**L)
        assert yield_fraction==z/(L*final_z) and yield_fraction>=z*z/2
        cases+=1
    return cases


if __name__=="__main__":
    count,transverse=exhaustive_geometry()
    print(f"All {count} three-site codes: {transverse} transverse for fixed axes.")
    rng=Random(1895)
    for n in (2,3,4,5):
        for _ in range(2):
            rows=random_code(n,n-1,rng)
            for good,bad in ((1,1),(3,2)):
                check_code(n,rows,good,bad)
    print("16 complete code/noise tables agree with direct Pauli enumeration, the Fourier law, "
          "the transverse majority formula, and the logical-coset square norm.")
    prefix=[165,643,211]
    fixed,guided=guided_last_check(5,prefix,3,2)
    assert fixed == Fraction(1,5) and guided == Fraction(12001,50625)
    print(f"Five-site illustrative prefix {prefix}: fixed {fixed}, public adaptation {guided}.")
    for pre in (prefix,[815,287,634]):
        print(f"Near-threshold slopes, {pre}: {tangent_scores(5,pre)}")
    print(f"{physical_projection()} direct joint quantum projection probabilities agree.")
    print(f"{check_small_error_conversion()} ordinary near-face recurrences reproduce the exact yield and gain.")
    print(f"One syndrome bit queried by the helper: exact classical trace distance {check_hints()}.")
    transverse_limit=prod(1/(1+2.0**(-j)) for j in range(2,70))
    p=transverse_limit/4
    f=(1+erf(1))/2
    print(f"One late axis bit, x=2/sqrt(n): success {p:.10f}, fidelity {f:.10f}, "
          f"weighted advantage {p*(2*f-1):.10f}.")
    print(f"All axes retained, x=2.5/sqrt(n): success 0.25, limiting fidelity at least "
          f"{1-0.75*erfc(1.25):.10f}.")
