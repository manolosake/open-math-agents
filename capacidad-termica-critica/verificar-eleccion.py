"""Enumeración exacta de controles CSS para errores Bernoulli independientes."""
from fractions import Fraction as Q
from itertools import combinations, product

def parity(a, b):
    return (a & b).bit_count() % 2

def span(rows):
    space = {0}
    for r in rows:
        space |= {r ^ a for a in space}
    return frozenset(space)

def linear_bases(n):
    """Una base por subespacio, en forma escalonada reducida binaria."""
    for rank in range(n + 1):
        for pivots in combinations(range(n), rank):
            free = [(i, j) for i, p in enumerate(pivots)
                    for j in range(p + 1, n) if j not in pivots]
            for flags in product(range(2), repeat=len(free)):
                rows = [1 << p for p in pivots]
                for bit, (i, j) in zip(flags, free):
                    rows[i] |= bit << j
                yield rows

def syndrome(rows, word):
    return sum(parity(row, word) << i for i, row in enumerate(rows))

def table(n, rows, x):
    """p=1/3, q=(1-3x)/4. Incluye las derivadas evaluadas en cero."""
    H = span(rows)
    words = range(1 << n)
    coset = [min(a ^ h for h in H) for a in words]
    labels = sorted(set(coset))
    prob = {y: Q(0) for y in labels}
    deriv = {y: Q(0) for y in labels}
    q = (1-3*x)/4
    bits = [[] for _ in H]
    for d in words:
        w = d.bit_count()
        bits[syndrome(rows, d)].append((d, Q(2**(n-w), 3**n)))
        y = coset[d]
        prob[y] += q**w * (1-q)**(n-w)
        deriv[y] += Q(3**(n-w), 4**n)*(n-4*w)
    assert sum(prob.values()) == 1 and sum(deriv.values()) == 0
    return H, coset, labels, bits, prob, deriv

def values(n, rows, x=Q(0), check=True):
    H, coset, labels, bits, prob, deriv = table(n, rows, x)
    T, finite = {}, {}
    a, b = Q(1,3), (1-3*x)/(3+3*x)
    def r(t,v):
        return sum(t**(v^h).bit_count() for h in H)/sum(t**h.bit_count() for h in H)
    for v in labels[1:]:
        ceiling = (1+r(a,v))/(2*(1+r(b,v)))
        for s, bw in enumerate(bits):
            m = sum(z for _,z in bw)
            u = sum(z for d,z in bw if not parity(d,v))
            B = max(u, m-u)
            tangent = score = Q(0)
            for y in labels:
                other = coset[y^v]
                if y >= other:
                    continue
                l0, l1 = prob[y], prob[other]
                P = m*(l0+l1)
                gap = 2*B*max(l0,l1)-P
                if check:
                    assert B*max(l0,l1)/P <= ceiling
                    if y == s == 0:
                        assert B*max(l0,l1)/P == ceiling
                score += max(Q(0),gap)**2/P
                if x == 0:
                    assert gap <= 0
                    if gap == 0:
                        best = max(deriv[j] for j in (y,other) if prob[j] == max(l0,l1))
                        slope = 2*B*best-m*(deriv[y]+deriv[other])
                        tangent += max(Q(0),slope)**2/P
            T[s,v], finite[s,v] = tangent,score
    return T,finite,labels[1:],len(H)

def report(n,rows):
    tangent,_,labels,ns = values(n,rows)
    fixed = {v:sum(tangent[s,v] for s in range(ns)) for v in labels}
    adaptive = sum(max(tangent[s,v] for v in labels) for s in range(ns))
    print("Fijo",fixed,"adaptativo",adaptive)
    print("Aportes por elección", tangent)
    _,finite,_,_ = values(n, rows, Q(1,100))
    fixed_x = max(sum(finite[s,v] for s in range(ns)) for v in labels)
    adaptive_x = sum(max(finite[s,v] for v in labels) for s in range(ns))
    print("x=1/100",fixed_x,adaptive_x)
    assert adaptive > max(fixed.values()) and adaptive_x > fixed_x

if __name__ == "__main__":
    report(3,[3])
    count=0
    for n in range(1,5):
        for rows in linear_bases(n):
            if len(rows)<n:
                for x in (Q(0),Q(1,40),-Q(1,40)):
                    values(n,rows,x)
                    count+=1
    print("Tablas de código y ruido verificadas exactamente", count)
