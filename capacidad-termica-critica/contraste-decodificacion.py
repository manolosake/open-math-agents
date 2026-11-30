"""Contraste de los filtros en Hilbert y de la reducción a soporte corto.
La comprobación de matrices pequeñas requiere NumPy."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path
import numpy as np

m = run_path(str(Path(__file__).with_name("verificar-decodificacion.py")))
par, mapa, forma, datos = [m[k] for k in ("par","mapa","forma","datos")]
I = np.eye(2); X = np.array([[0,1],[1,0]]); Z=np.diag([1,-1]); Y=1j*X@Z

def pauli(n,a,b):
    mat=np.ones((1,1))
    for j in reversed(range(n)):
        k=((a>>j)&1)+2*((b>>j)&1)
        mat=np.kron(mat,[I,X,Z,Y][k])
    return mat

def proj(n,gs,alpha):
    d=2**n
    V=np.eye(d,dtype=complex)
    for j,(a,b) in enumerate(gs):
        V=V@((np.eye(d)+(-1)**((alpha>>j)&1)*pauli(n,a,b))/2)
    return V

@lru_cache(None)
def fuente(n,x):
    d=2**n
    rho=np.zeros((d*d,d*d))
    for a,b in product(range(d),repeat=2):
        labels=np.array([(-1)**par(b&i) for i in range(d)])/np.sqrt(d)
        idx=np.array([d*i+(i^a) for i in range(d)])
        w=(a|b).bit_count()
        p=float(((1+x)/2)**(n-w)*((1-x)/6)**w)
        rho[np.ix_(idx,idx)]+=p*np.outer(labels,labels)
    return rho

def pesos_matriz(n,gs,al,be,az,bz,x):
    size=2**(n-1)
    A=proj(n,gs,al).conjugate()[[az,az+size],:]
    B=proj(n,gs,be)[[bz,bz+size],:]
    C=np.kron(A,B)
    v=C@fuente(n,x)@C.conjugate().T
    if abs(np.trace(v))<1e-13:return None
    return v/np.trace(v)

def bellbasis():
    V=np.zeros((4,4))
    for a,b in product(range(2),repeat=2):
        V[a,a+2*b]=2**-.5;V[2+(1^a),a+2*b]=(-1)**b*2**-.5
    return V

def check_matrices():
    x=F(1,17); V=bellbasis();count=0
    for n,gs in [(3,[(5,2)]),(4,[(9,2),(6,1)]),(3,[(7,7),(1,4)])]:
        for al,be,az,bz in product(range(1<<len(gs)),range(1<<len(gs)),range(1<<(n-1)),[0,1]):
            a=pesos_matriz(n,gs,al,be,az,bz,x)
            p=datos(n,gs,x,az^bz,al^be)
            assert a is not None and np.max(np.abs(V.T@a@V-np.diag([float(v/sum(p)) for v in p])))<1e-11
            count+=1
    # Un generador diagonal en todos los sitios medidos fija la base local del superviviente.
    for gs in [[(4,3)],[(0,5)],[(4,3),(3,0)]]:
        for al,be,az,bz in product(range(1<<len(gs)),range(1<<len(gs)),range(4),range(4)):
            a=pesos_matriz(3,gs,al,be,az,bz,x)
            if a is None:continue
            pt=a.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4)
            assert np.linalg.eigvalsh(pt)[0]>-1e-10
    # Generador del núcleo trivial en el superviviente. Ambas descripciones coinciden.
    gs=[(0,3),(7,0)]
    for al,be,az,bz in product(range(4),range(4),range(4),range(4)):
        a=pesos_matriz(3,gs,al,be,az,bz,x)
        if a is None:continue
        p=datos(3,gs[1:],x,az^bz,(al^be)>>1)
        assert np.max(np.abs(V.T@a@V-np.diag([float(v/sum(p)) for v in p])))<1e-11
    print(count,"ramas de rango completo cotejadas con proyectores complejos; dos casos del núcleo verificados")

def caso_soporte():
    # Tres controles; los dos cortos sólo cambian bits en los tres primeros sitios.
    n=8;other=(1<<(n-1))-1
    aa=[(1<<7)|3,6,120]
    bb=[24,0,0]
    # Los Z en posiciones externas de la primera palabra tienen paridad par en 120.
    gs=list(zip(aa,bb));k=2; rank=3; x=F(1,13)
    theta=(1+2*x)/(2+x); bitp=(1-x)/3; a0=(1+x)/2;err=(1-x)/6
    st=[a&other for a in aa]
    short=sum(1<<j for j in (0,1,2));outside=other^short
    reduced=[(3|(1<<3),0),(6,0)]
    small_memo={}
    for r,y in product((0,5,45,103),range(8)):
        trunc=[F(0)]*4; mixture=[F(0)]*4
        for v in range(1<<rank):
            bits=r^mapa(st,v)
            for target in range(4):
                jbit,jphase=target%2,target//2
                d=y^forma(bb,bits)^(1 if jphase else 0)
                # Único Pauli no trivial en la salida es X para el primer generador.
                lab=target^(v&1)
                walsh=sum((-1)**par(u&d)*theta**mapa(st,u).bit_count()
                          for u in range(1<<k) if not (mapa(st,u)&bits))
                pc=bitp**bits.bit_count()*(1-bitp)**((n-1)-bits.bit_count())
                trunc[lab]+=(a0 if target==0 else err)*pc*walsh/(1<<rank)
        for v0 in (0,4):
            bv=r^mapa(st,v0)
            outwt=(bv&outside).bit_count()
            ext=bitp**outwt*(1-bitp)**(outside.bit_count()-outwt)
            rawdata=(bv&short,(y^forma(bb,bv&outside))&3)
            if rawdata not in small_memo:
                small_memo[rawdata]=datos(4,reduced,x,*rawdata)
            for j,q in enumerate(small_memo[rawdata]):
                mixture[j]+=ext*q/2
        assert trunc==mixture
    print("32 transcripciones verifican exactamente la mezcla de filtros sobre el soporte corto")

if __name__=="__main__":
    check_matrices()
    caso_soporte()
