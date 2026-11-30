"""Bases disjuntas, decodificación y ley de síndrome en aritmética racional."""
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
from runpy import run_path
from random import Random


def dot(a, b):
    return (a & b).bit_count() % 2


def span(words):
    s = {0}
    for a in words:
        s.update(a ^ b for b in tuple(s))
    return frozenset(s)


def rank(words):
    return len(span(words)).bit_length()-1


def verify_packing(cols, L):
    n = len(cols)
    cand = [(m, tuple(cols[i] for i in range(n) if m>>i & 1)) for m in range(2**n)]
    cost, mask, vecs = min((n-len(v)+L*rank(v),m,v) for m,v in cand)
    target = span(vecs)
    dim = rank(vecs)
    assert cost <= L*rank(cols)
    feasible = [m for m,v in cand if m & mask == m and len(v) == dim and span(v) == target]
    def dfs(taken, choices):
        if len(choices) == L:
            return choices
        for m in feasible:
            if not m & taken:
                sol = dfs(taken | m, choices+[m])
                if sol is not None:
                    return sol
        return None
    chosen = dfs(0, [])
    assert chosen is not None
    # En todos los espacios de filas, las coordenadas son idénticas hasta cambio de base.
    table = set()
    bases = [[cols[i] for i in range(n) if m>>i & 1] for m in chosen]
    for u in range(2**max(cols,default=0).bit_length()):
        table.add(tuple(tuple(dot(v,u) for v in b) for b in bases))
    assert len(table) == 2**dim
    a=F(7,8)
    z=sum(a**sum(sum(row) for row in w) for w in table)
    assert z <= (1+a**L)**dim
    assert n-mask.bit_count()+len(chosen)*dim == cost
    return 1


def pilot_laws(n, h, kept, x, kind):
    # Una comprobación Z de soporte h, una máscara W(u)=Z^{uh}.
    # Se comparan la rama real con s(E) y la que sortea el síndrome al principio.
    probs=[(1+x)/2]+[(1-x)/6]*3
    real, fake = {}, {}
    observed=set()
    def add(dct, key, p):
        dct[key]=dct.get(key,F(0))+p
    def plan(s, sample, used):
        if kind=="fixed":
            i=len(used)
            return None if i==n-kept else (i,0)
        if len(used)==n-kept:
            return None
        available=[i for i in range(n) if i not in used]
        parity=(s if kind=="feedback" else 0) ^ (sum(sample)&1)
        i=available[-1 if parity else 0]
        return i,0
    for es in product(range(4),repeat=n):
        d=sum((b&1)<<i for i,b in enumerate(es))
        syndrome=dot(d,h)
        raw=prod(probs[b] for b in es)/2
        for u in range(2):
            for s in range(2):
                used,signs=[],[]
                while (p:=plan(s,signs,used)) is not None:
                    i,axis=p
                    assert axis==0
                    used.append(i)
                    signs.append((es[i]>>1) ^ (u*(h>>i & 1)))
                r=tuple(i for i in range(n) if i not in used)
                obs=(tuple(used),tuple(signs))
                observed.add(obs)
                mask=tuple(u*(h>>i&1) for i in r)
                errs=tuple(es[i] for i in r)
                key=(s,obs,mask,errs,u)
                add(fake,key,raw/2)
                if s==syndrome:
                    add(real,key,raw)
    assert sum(fake.values())==sum(real.values())==1
    def tv(a,b):
        return sum(abs(a.get(k,0)-b.get(k,0)) for k in (a.keys() | b.keys()))/2
    g=(1+2*x)/(2+x)
    eta=max(g**sum((h>>i)&1 for i in used) for used,_ in observed)
    assert tv(real,fake)<=eta/2
    if kind!="feedback":
        # La máscara se estima por máxima probabilidad con todos los valores de z.
        msg={}
        for (s,obs,mask,errs,u),p in real.items():
            msg.setdefault(obs,{}).setdefault(mask,F(0))
            msg[obs][mask]+=p
        guess={z:max(d,key=d.get) for z,d in msg.items()}
        eps=1-sum(max(d.values()) for d in msg.values())
        out={}; flags={}
        for (s,obs,mask,errs,u),p in real.items():
            exposed=tuple(e ^ (2*(j^k)) for e,j,k in zip(errs,mask,guess[obs]))
            add(out,(s,obs,exposed),p); add(flags,(s,obs),p)
        indep={(s,z,e):p*prod(probs[j] for j in e)
               for (s,z),p in flags.items() for e in product(range(4),repeat=kept)}
        dist=tv(out,indep)
        if kind=="fixed":
            assert dist<=5*eps
        else:
            lam=(2*g-1)**2/(g*(1-g))
            # cota con marginal auténtica, epsilon + 2*sqrt{2*epsilon*(1+lambda)^t}.
            assert max(F(0),dist-eps)**2 <= 8*eps*(1+lam)**(n-kept)
    return 1


if __name__=="__main__":
    rng=Random(61129)
    r=sum(verify_packing(tuple(rng.randrange(8) for _ in range(n)),L)
          for n in (4,5,7,8) for L in (2,3) for _ in range(7))
    print(r,"particiones de columnas y enumeradores de peso.")
    print(sum(pilot_laws(n,h,k,x,how) for n,h,k in ((3,7,1),(4,13,1),(4,15,2))
              for x in (F(0),F(1,30),F(1,10)) for how in ("fixed","adaptive","feedback")),
          "comparaciones exactas de síndromes y pilotos.")
    other=Path(__file__).with_name("verificar-paridades-y-codigos.py")
    f=run_path(str(other))["excess"]
    for delta,p,k in ((.10,.5,51),(.05,.5,216),(.02,.5,1405),(.10,1.,144),(.05,1.,614),(.02,1.,3998)):
        assert f(k-1,delta,p,.9)>0>f(k,delta,p,.9)
    print("Los seis cortes gamma verificados en ambos enteros adyacentes.")
