"""Comprobaciones de las cotas por rango, la fuente modular y la recuperación de un doblete."""
from fractions import Fraction as Q
from itertools import product
from math import cos,exp,pi,sin
from pathlib import Path
from runpy import run_path
lib=run_path(str(Path(__file__).with_name("verificar-eleccion.py")))
span=lib["span"]; syn=lib["syndrome"]; parity=lib["parity"]
def rank(labels): return len(span(labels)).bit_length()-1

def check_swaps():
    laws=[[Q(1,7),Q(2,7),Q(4,7)],[Q(3,8),Q(1,8),Q(4,8)],[Q(1,3),Q(1,2),Q(1,6)]]
    scores=[[1,6,-2],[0,-2,7],[-5,3,8]]
    centered=[[s-sum(a*b for a,b in zip(f,p)) for s in f] for f,p in zip(scores,laws)]
    osc=max(max(f)-min(f) for f in scores)
    tables=0
    for t in range(1,55):
        maps=[[(t*(i+2)*(k+1)+k*k+i) % 8 for k in range(3)] for i in range(3)]
        dif=[row[k]^row[0] for row in maps for k in (1,2)]
        R=rank(dif)
        atoms={}
        for w in product(range(3),repeat=3):
            y=maps[0][w[0]]^maps[1][w[1]]^maps[2][w[2]]
            pr=laws[0][w[0]]*laws[1][w[1]]*laws[2][w[2]]
            deriv=pr*sum(centered[i][k] for i,k in enumerate(w))
            m,dm=atoms.get(y,(0,0)); atoms[y]=(m+pr,dm+deriv)
        for m,dm in atoms.values():
            assert abs(dm)<=m*R*osc
            tables+=1
    print("Átomos del lema de intercambio",tables)

def check_activation():
    count=0
    for n in range(1,6):
        for rows in lib["linear_bases"](n):
            for p in [Q(1,6),Q(1,3)]:
                probs={}; deriv={}
                for w in range(1<<n):
                    s=syn(rows,w); d=w.bit_count()
                    mass=p**d*(1-p)**(n-d)
                    probs[s]=probs.get(s,0)+mass
                    deriv[s]=deriv.get(s,0)+mass*(d/p-(n-d)/(1-p))
                for s,m in probs.items():
                    assert p*abs(deriv[s])<=len(rows)*m
                    count+=1
    print("Átomos de Bernoulli",count)

def check_doublets():
    for C in [Q(i,12) for i in range(13)]:
        for H in [Q(i,12) for i in range(13)]:
            for L in [Q(i,12) for i in range(13) if Q(i,12)<=H]:
                if C*C<=H*L: opt=0
                elif C<=H: opt=C*C/H-L
                else: opt=2*C-H-L
                v=0 if C*C<=H*L else min(1,C/H) if H else 1
                assert max(0,2*C*v-H*v*v-L)==opt
                for r in range(0,13,2):
                    for s in range(0,13,2):
                        a,b=Q(r,12),Q(s,12)
                        assert 2*C*a*b-H*a*a-L*b*b<=opt
    # Suma directa de los estados de Weyl, sin reutilizar las fórmulas de las masas.
    for d in (3,5,7,11):
        U=[(j+1)/sum(range(1,d+1)) for j in range(d)]
        V=[(d-j)**2/sum(k*k for k in range(1,d+1)) for j in range(d)]
        for sh in range(d):
            for gap in range(1,d):
                proj=[[0j]*4 for _ in range(4)]
                for m,k in product(range(d),repeat=2):
                    amp=[0j]*4
                    for a,i in enumerate([0,gap]):
                        j=(i+m-sh)%d
                        if j in [0,gap]:
                            phase=2*pi*k*i/d
                            amp[2*a+int(j==gap)]=complex(cos(phase),sin(phase))/d**.5
                    for i,j in product(range(4),repeat=2):
                        proj[i][j]+=U[m]*V[k]*amp[i]*amp[j].conjugate()
                phi=abs(sum(v*complex(cos(2*pi*k*gap/d),sin(2*pi*k*gap/d)) for k,v in enumerate(V)))
                expect=[U[sh],U[(sh+gap)%d],U[(sh-gap)%d],U[sh]]
                assert max(abs(proj[i][i]-expect[i]/d) for i in range(4))<1e-12
                assert abs(abs(proj[0][3])-U[sh]*phi/d)<1e-12
                assert all(abs(proj[i][j])<1e-12 for i,j in product(range(4),repeat=2)
                           if i!=j and {i,j}!={0,3})
    print("Óptimo escalar y proyección directa en cuatro dimensiones primas correctos.")

if __name__=="__main__":
    check_swaps()
    check_activation()
    check_doublets()
