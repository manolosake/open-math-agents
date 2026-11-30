"""Comprobaciones independientes por probabilidades a ambos lados del borde."""
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from fractions import Fraction as F
from math import prod, sqrt
import json

root = Path(__file__).resolve().parent
spec = spec_from_file_location("exacto", root/"verificar-reagrupacion.py")
exacto = module_from_spec(spec)
spec.loader.exec_module(exacto)

def letras(e,n):
    return [(e // 4**i) % 4 for i in range(n)]

@lru_cache(None)
def anticonmuta(a,b):
    x,y = letras(a,4),letras(b,4)
    return sum(s>0 and t>0 and s!=t for s,t in zip(x,y)) % 2

@lru_cache(None)
def etiquetas(n,s):
    t = next(e for e in range(4**n) if anticonmuta(e,s))
    base = [s,t]
    for _ in range(n-1):
        espacio = [e for e in range(1,4**n) if all(not anticonmuta(e,h) for h in base)]
        x = min(espacio)
        z = min(e for e in espacio if anticonmuta(x,e))
        base.extend((x,z))
    et = [(anticonmuta(s,e),sum(4**j*(anticonmuta(e,base[3+2*j])+
            2*anticonmuta(e,base[2+2*j])) for j in range(n-1))) for e in range(4**n)]
    assert len(set(et))==2*4**(n-1)
    return et

def cond(q,n,s,b):
    out = [0.0]*(4**(n-1))
    for p,(bit,j) in zip(q,etiquetas(n,s)):
        if bit==b:out[j]+=p
    return out

def normal(q):
    p=sum(q)
    return p,[v/p for v in q]

def word(s):
    return sum(4**j*"IXZY".index(x) for j,x in enumerate(s))

def circuit(z,x,rule,plans):
    unit=[(1+x)/2,*[(1-x)*j/20000 for j in z]]
    n=2 if rule=="B" else 4
    raw=[prod(unit[j] for j in letras(e,n)) for e in range(4**n)]
    out={}
    def done(name,q,coef):
        p,s=normal(q)
        out[name]=(coef*p,2*max(s)-1)
    if n==2:
        q=[0.0]*4
        for e,v in enumerate(raw):
            if not anticonmuta(e,word("XX")):
                k=anticonmuta(e,word("ZZ"))+2*anticonmuta(e,word("IX"))
                q[k]+=v
        done("B",q,.5)
        return out
    table=(("IIZZ","IIXX","ZIIZ"),("IIXX","IIIX","IIZZ"),
           ("IIIX","IIXI","IZZI"),("IIXI","IIIX","ZIIZ"))
    low={}
    for e,p in enumerate(raw):
        a=anticonmuta(e,word("XXXX"))
        b=anticonmuta(e,word("IXXI" if a else "ZZII"))
        if (a,b)==(0,0):continue
        s,u,v=map(word,table[2*a+b])
        c=anticonmuta(e,s)
        if a==0 and c==1:continue
        k=anticonmuta(e,v)+2*anticonmuta(e,u)
        low.setdefault(f"{a}{b}{c}",[0.0]*4)[k]+=p
    for k,v in low.items():done(k,v,1/4)
    one=word("XXXX");two=etiquetas(4,one)[word("ZZII")][1]
    p,high=normal(cond(cond(raw,4,one,0),3,two,0))
    def visit(plan,state,ac,name):
        if isinstance(plan,int):
            if plan:
                for b in (0,1):done(name+str(b),cond(state,2,plan,b),ac)
            return
        a,l,ls,r,rs=plan
        joint=[s*t for t in state for s in state]
        for b,(s,next_pair) in enumerate(((l,ls),(r,rs))):
            if not s:continue
            mid=cond(joint,4,a,b)
            for c in (0,1):
                p,child=normal(cond(mid,3,s,c))
                visit(next_pair[c],child,ac*p/2,f"{name}{b}{c}.")
    visit(plans[rule],high,p/4,"H")
    return out

def check_plan(data):
    h=1e-5
    comparisons=0
    for row in data["rows"]:
        z,rule=row["z"],row["rule"]
        ref=exacto.output_branches(z,rule,data["plans"])
        q0,qhi,qlo=[circuit(z,x,rule,data["plans"]) for x in (0,h,-h)]
        for key,(c,g,w) in ref.items():
            assert abs(q0[key][0]-float(c)) < 2e-13
            assert abs(q0[key][1]) < 5e-13
            numeric=(qhi[key][1]-qlo[key][1])/(2*h)
            assert abs(numeric-float(g)) < 4e-6*max(1,float(g)),(key,g,numeric)
            comparisons+=1
    print(comparisons,"masas y pendientes contrastadas por probabilidades normalizadas")

def check_general():
    for n in range(2,7):
        size=4**n
        weight=[letras(e,n).count(0) for e in range(size)]
        p=[F(1,2**n*3**(n-k)) for k in weight]
        L=[2*k-n for k in weight]
        assert sum(p)==1 and sum(v*l*l for v,l in zip(p,L))==n
        diag=[(-1)**k for k in weight]
        assert sum(d for k,d in zip(weight,diag) if k in (0,n)) == 3**n+(-1)**n
        # Grupo de dos palabras X que conmutan. Comparación exacta de ambas varianzas.
        s=sum(4**i for i in range(n) if i%2==0)
        t=sum(4**i for i in range(n) if i%2==1)
        group=(0,s,t,s^t)
        total=F(0)
        loss=F(0)
        for e in range(size):
            cl=sorted(e^u for u in group)
            if e!=cl[0]:continue
            mass=sum(p[j] for j in cl)
            total+=(sum(p[j]*L[j] for j in cl))**2/mass
            loss+=sum(p[j]*p[k]*(L[j]-L[k])**2 for i,j in enumerate(cl) for k in cl[i+1:])/mass
        assert total+loss==n
        B=1/3+1/(3**0.5)
        def wt(v):return n-letras(v,n).count(0)
        bound=sum(2*wt(u)/sqrt(12)*B**(wt(u)-1) for u in group[1:])
        assert float(loss)<=bound+1e-12
    print("Identidades del efecto transpuesto y de Fisher contrastadas para n de 2 a 6")
    columns=range(1,256)
    for u in range(1,256):
        assert sum((u & v).bit_count()%2 for v in columns)==128
    a=F(2,5)
    B=F(911,1000)
    assert 3*(B-F(1,3))**2>1 and 3*F(578,1000)**2>1
    loss_upper=255*128*F(578,1000)*B**127
    marginal_upper=(1+(a+2*a*a+3*255*a**64)/(1-255*a**128))/4
    assert 255-loss_upper>F(25486,100)
    assert marginal_upper<F(431,1000)
    print("255 pares: 255 pesos iguales a 128, Fisher > 254.86, fidelidad < 0.431")
if __name__=="__main__":
    check_plan(json.loads((root/"certificado-reagrupacion.json").read_text(encoding="utf-8")))
    check_general()
