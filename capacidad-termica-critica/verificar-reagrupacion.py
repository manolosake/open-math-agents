"""Certificado de LOCC en el borde separable. Requiere sólo Python >= 3.10."""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import json
from math import prod

def pauli(word):
    return sum("IXZY".index(p) << (2*j) for j, p in enumerate(word))

def symp(a, b):
    return (((a & (b >> 1)) ^ (b & (a >> 1))) & 0x55555555).bit_count() % 2

@lru_cache(None)
def parity_map(n, s):
    """Síndrome y etiqueta lógica en una base simpléctica fija."""
    assert 0 < s < 4**n
    t = next(v for v in range(1, 4**n) if symp(s, v))
    span = [v for v in range(1, 4**n) if not (symp(v,s) or symp(v,t))]
    logical = []
    while span:
        x = span[0]
        z = next(v for v in span if symp(x, v))
        logical.append((x, z))
        span = [v for v in span if not (symp(v,x) or symp(v,z))]
    assert len(logical) == n-1
    return [(symp(e,s), sum((symp(e,z) + 2*symp(e,x)) << (2*j)
                             for j,(x,z) in enumerate(logical))) for e in range(4**n)]

def block(z, n):
    den = sum(z)
    unit = [den, *z]
    probabilities, derivatives = [], []
    for e in range(4**n):
        letters = [(e >> (2*j)) & 3 for j in range(n)]
        mass = prod(unit[k] for k in letters)
        probabilities.append(mass)
        derivatives.append(mass * (2*letters.count(0)-n))
    assert sum(probabilities) == (2*den)**n and sum(derivatives) == 0
    return probabilities, derivatives

def project(state, n, s, b):
    out = [0]*(4**(n-1))
    der = out.copy()
    for (syndrome,k), p, d in zip(parity_map(n,s), *state):
        if b == syndrome:
            out[k] += p
            der[k] += d
    return out, der

def twins(state):
    p, d = state
    return ([a*b for b in p for a in p],
            [d[i]*p[j] + p[i]*d[j] for j in range(len(p)) for i in range(len(p))])

def primary(z, short):
    """Bloque B o prefijo óptimo usado previamente. Acumula las hojas normales."""
    n = 2 if short else 4
    raw = block(z,n)
    norm = sum(raw[0])
    out = {}
    table = (None,("IIXX","IIIX","IIZZ"),
             ("IIIX","IIXI","IZZI"),("IIXI","IIIX","ZIIZ"))
    for e,(p,d) in enumerate(zip(*raw)):
        if short:
            if symp(e,pauli("XX")): continue
            name = "B"
            x,zlog = pauli("IX"),pauli("ZZ")
        else:
            a = symp(e,pauli("XXXX"))
            b = symp(e,pauli("IXXI" if a else "ZZII"))
            if (a,b) == (0,0): continue
            check,x,zlog = map(pauli,table[2*a+b])
            c = symp(e,check)
            if a == 0 and c: continue
            name = f"{a}{b}{c}"
        k = symp(e,zlog)+2*symp(e,x)
        q, dq = out.setdefault(name,([0]*4,[0]*4))
        q[k] += p
        dq[k] += d
    direct = {}
    for key,st in out.items():
        item = terminal(st, F(sum(st[0]), n*norm))
        if item is not None:
            direct[key] = item
    if short:
        return direct, None, None
    s1,s2 = pauli("XXXX"),pauli("ZZII")
    syn,second = parity_map(4,s1)[s2]
    assert syn == 0
    high = project(project(raw,4,s1,0),3,second,0)
    return direct, high, F(sum(high[0]),4*norm)

def terminal(state, coefficient):
    """Coeficiente por par de entrada, derivada del exceso y forma de error."""
    q, d = state
    total = sum(q)
    k = max(range(4),key=q.__getitem__)
    if total == 0 or 2*q[k] != total: return None
    gain = F(2*d[k]-sum(d),total)
    if gain <= 0: return None
    w = sorted(F(2*p,total) for i,p in enumerate(q) if i != k)
    assert all(w) and sum(w) == 1 and q.count(q[k]) == 1
    return coefficient, gain, w

def evaluate(plan, state, coef, prefix):
    """Un entero mide una paridad. Una lista empareja dos estados de la misma rama."""
    total = sum(state[0])
    assert total > 0
    if isinstance(plan,int):
        if plan == 0: return {}
        assert 0 < plan < 16
        ends = {}
        for bit in (0,1):
            child = project(state,2,plan,bit)
            result = terminal(child,coef*F(sum(child[0]),total))
            if result is not None: ends[f"{prefix}{bit}"] = result
        return ends
    first, left, subleft, right, subright = plan
    both = twins(state)
    assert sum(both[0]) == total*total
    ends = {}
    for b,(sec,sub) in enumerate(((left,subleft),(right,subright))):
        if sec == 0: continue
        mid = project(both,4,first,b)
        for c in (0,1):
            child = project(mid,3,sec,c)
            # La probabilidad condicional se paga después de emparejar dos
            # historiales idénticos entre muchas realizaciones independientes.
            factor = F(sum(child[0]),2*total*total)
            if factor:
                ends.update(evaluate(sub[c],child,coef*factor,f"{prefix}{b}{c}."))
    return ends

def output_branches(z, rule, plans, precomputed=None):
    direct, high, coef = precomputed if precomputed is not None else primary(z,rule=="B")
    if rule == "B": return direct
    leaves = direct.copy()
    leaves.update(evaluate(plans[rule],high,coef,"H"))
    return leaves

def power_bounds(a, p, q, grid=10**10):
    """Dos racionales que encierran a**(p/q) mediante comparación de enteros."""
    assert a > 0 and p > 0 and q > 0
    target = (grid**q * a.numerator**p)//a.denominator**p
    lo, hi = 0, 1 << ((target.bit_length()+q-1)//q)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**q <= target: lo = mid
        else: hi = mid
    assert lo**q <= target < (lo+1)**q
    return F(lo,grid), F(lo+1,grid)

def verify(data):
    rows = data["rows"]
    beta, gamma = data["beta"],data["gamma"]
    slack = F(999999,1000000)
    min_amp, lower, upper, residual, max_yield = [], [], [], [], []
    total_leaves = 0
    for i,row in enumerate(rows):
        assert len(row["z"]) == 3 and sorted(row["z"]) == row["z"] and sum(row["z"])==10000
        assert row["v"] > 0
        branches = output_branches(row["z"],row["rule"],data["plans"])
        assert set(row["targets"]) == set(branches)
        total_leaves += len(branches)
        lo, hi, mass = F(0), F(0), F(0)
        for name,(c,g,w) in branches.items():
            dest = rows[row["targets"][name]]
            z = [F(k,10000) for k in dest["z"]]
            lam = slack*min(F(1),z[0]/w[0],sum(z[:2])/sum(w[:2]))
            ex = lam*g
            min_amp.append(ex)
            residual.extend((1-lam,z[0]-lam*w[0],sum(z[:2])-lam*sum(w[:2])))
            factor = c*F(dest["v"],row["v"])
            lo += factor*power_bounds(ex,*beta)[0]
            hi += factor*power_bounds(ex,*gamma)[1]
            mass += c
        lower.append(lo)
        upper.append(hi)
        max_yield.append(mass)
        print(f"tipo {i:2}: hojas {len(branches):2}, R_beta >= {float(lo):.9f}, R_gamma <= {float(hi):.9f}")
    assert min(lower) > F(100036,100000) and max(upper) < F(972,1000)
    assert min(min_amp) > F(126,100)
    assert beta == [92,25] and gamma == [18,5]
    assert len(rows) == 66 and total_leaves == 1533
    assert max(max_yield) <= F(1,2) and min(residual)>0
    init = [F(k,10000) for k in rows[data["initial"]]["z"]]
    assert F(1,6)<init[0] and F(1,3)<sum(init[:2])
    print("total de hojas",total_leaves)
    print("menor amplificación",float(min(min_amp)),"menor holgura",float(min(residual)))
    print("mínimo R_beta",float(min(lower)),"máximo R_gamma",float(max(upper)))
    print("mayor fracción de pares devueltos",float(max(max_yield)))
    return min(lower), max(upper), min(min_amp), min(residual)

if __name__ == "__main__":
    file = Path(__file__).with_name("certificado-reagrupacion.json")
    verify(json.loads(file.read_text(encoding="utf-8")))
