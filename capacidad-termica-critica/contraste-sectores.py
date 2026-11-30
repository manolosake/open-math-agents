"""Reconstruye todas las matrices de Specht en n<=4. Requiere NumPy."""
from fractions import Fraction as F
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import permutations
from math import factorial, sqrt
from pathlib import Path
import numpy as np

spec = spec_from_file_location("busqueda",Path(__file__).with_name("buscar-sectores.py"))
s = module_from_spec(spec)
spec.loader.exec_module(s)


@lru_cache(None)
def cuadros(forma):
    if not forma:
        return [()]
    lista = []
    for i,k in enumerate(forma):
        if i+1<len(forma) and k==forma[i+1]:
            continue
        menor = list(forma)
        menor[i] -= 1
        menor = tuple(v for v in menor if v>0)
        lista.extend(tabla+((i,k-1),) for tabla in cuadros(menor))
    return lista


def representacion(forma,grupo):
    n = sum(forma)
    base = cuadros(forma)
    f = len(base)
    gen = []
    iden = tuple(range(n))
    for i in range(n-1):
        S = np.zeros((f,f))
        for a,t in enumerate(base):
            r,c = t[i]
            rr,cc = t[i+1]
            dif = (cc-rr)-(c-r)
            S[a,a] = 1/dif
            if abs(dif)>1:
                tt=t[:i]+(t[i+1],t[i])+t[i+2:]
                S[base.index(tt),a] = sqrt(1-1/dif**2)
        assert np.allclose(S@S,np.eye(f))
        trans = iden[:i]+(i+1,i)+iden[i+2:]
        gen.append((trans,S))
    matrices = {iden:np.eye(f)}
    cola=[iden]
    while cola:
        p=cola.pop()
        for h,S in gen:
            ph=s.m.componer(p,h)
            nuevo=matrices[p]@S
            if ph not in matrices:
                matrices[ph]=nuevo
                cola.append(ph)
            else:
                assert np.allclose(matrices[ph],nuevo)
    mats=np.array([matrices[p] for p in grupo])
    for p,M in zip(grupo,mats):
        assert abs(M.trace()-s.caracter(forma,s.tipo(p)))<1e-10
    return mats


def validar(n,u):
    grupo = tuple(permutations(range(n)))
    formas = s.particiones(n,n)
    mats = {v:representacion(v,grupo) for v in formas}
    B = np.array([[float(1/s.m.denominador(p,q,F(1),u)) for q in grupo] for p in grupo])
    datos = s.tabla(n)
    vterm = sqrt(1.25-float(u))-.5
    r = vterm/(1+vterm)
    g = factorial(n)
    masa = 0
    norma = 0
    for a in formas:
        for b in formas:
            f,h = mats[a].shape[-1],mats[b].shape[-1]
            M = f*h/g**2 * np.einsum("pq,pki,qlj->ijkl",B,mats[a],mats[b],optimize=True)
            C = M.reshape(f*h,f*h)
            assert np.allclose(C,C.T) and np.linalg.eigvalsh(C)[0]>-1e-12
            masa += np.trace(C)
            norma += np.linalg.eigvalsh(C)[-1]
            for p in range(n-1):
                idx = grupo.index(tuple(range(p))+(p+1,p)+tuple(range(p+2,n)))
                S = np.kron(mats[a][idx],mats[b][idx])
                assert np.linalg.norm(S@C-C@S)<1e-9
            if u==0:
                assert np.linalg.eigvalsh(M.transpose(0,3,2,1).reshape(f*h,f*h))[0]>-1e-12
            if a==b and f>1:
                p,w=s.registro(datos,n,a,u)
                bell=np.eye(f).reshape(-1)/sqrt(f)
                assert abs(float(p)-np.trace(C))<1e-10 and abs(float(w)-bell@C@bell)<1e-10
    assert abs(masa-1)<1e-11
    upper=0
    for p in grupo:
        tr=1
        for ell in s.tipo(p):
            tr*=((1-r)**ell/(1-r**ell))**2
        assert abs(tr-B[grupo.index(p),grupo.index(p)])<1e-11
        upper+=sum(s.caracter(v,s.tipo(p)) for v in formas)*tr/g
    assert (1+vterm)**(-2*n)-1e-11<=norma<=upper+1e-11
    print("n =",n,"u =",u,"masa %.12f, suma de autovalores máximos %.9f, cota %.9f" %
          (masa,norma,upper))


if __name__=="__main__":
    for n in (2,3,4):
        for u in (F(0), F(1,8),F(3,4),F(1)):
            validar(n,u)
