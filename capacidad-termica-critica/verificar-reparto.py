"""Prueba finita del instrumento de Bob y de la referencia separable."""
from fractions import Fraction as F
from itertools import combinations,product
from math import comb, log, sqrt, atanh


def reparto(n, h, t, k):
    buenos=[]
    for word in combinations(range(n),h):
        w=set(word)
        num=sum(len(w.intersection(T))==k for T in combinations(range(n),t))
        buenos.append(num)
    fijo=comb(h,k)*comb(n-h,t-k)
    assert buenos==[fijo]*comb(n,h)
    assert comb(n,h)*fijo==comb(n,t)*comb(t,k)*comb(n-t,h-k)
    return 1


def comparador(x, k):
    q=(1-x)/3
    a=(1+2*x)/3
    v=k*(1-k)
    assert a-q==x
    assert q*q*v-(q*q*v)==0
    assert (1-q)**2*v-q*q*v>0
    g,h=a/(1-q),q/(1-q)
    assert g-h==x/(1-q)
    return g,h


def bregman(s, k):
    v=k*(1-k)
    u=sqrt(1-4*v*(1-s*s))
    lo,hi=(1-u)/2,(1+u)/2
    f=lo*log(lo)+hi*log(hi)
    fp=4*v*s*atanh(u)/u
    fpp=(4*v*s/u)**2/(1-u*u)+4*v*(1-4*v)*atanh(u)/u**3
    return f,fp,fpp


def matricial():
    import numpy as np
    pruebas=0
    for x,k in product((.002,.09,.25),(.001,.06,.2,.48,.5)):
        q,al=(1-x)/3,(1+2*x)/3
        def estado(coh):
            s=np.diag([(1-q)*(1-k),q*k,q*(1-k),(1-q)*k])
            s[0,3]=s[3,0]=coh*sqrt(k*(1-k))
            return s
        rho,tau=estado(al),estado(q)
        assert np.min(np.linalg.eigvalsh(tau.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4))) >= -1e-14
        def logm(s):
            v,u=np.linalg.eigh(s)
            return (u*np.log(v))@u.T
        d=np.trace(rho@(logm(rho)-logm(tau)))
        g,h=al/(1-q),q/(1-q)
        fg,_,_=bregman(g,k)
        fh,df,_=bregman(h,k)
        assert abs(d-(1-q)*(fg-fh-df*(g-h)))<2e-13
        pruebas+=1
    print(pruebas,'divergencias por diagonalización independiente.')


if __name__=='__main__':
    import sys
    ncasos=0
    for n in range(2,10):
        for h in range(n+1):
            for t in range(1,n+1):
                for k in range(max(0,t-n+h),min(h,t)+1):
                    ncasos+=reparto(n,h,t,k)
    print(ncasos,'normalizaciones exactas en una capa de peso.')
    for x,k in product((F(1,97),F(1,11),F(1,4)),(F(1,4096),F(1,7),F(1,2))):
        g,h=comparador(x,k)
        v=float(k*(1-k))
        for i in range(21):
            s=float(h+(g-h)*i/20)
            assert bregman(s,float(k))[2] <= 100*v*log(2/v)
    if '--matrices' in sys.argv:
        matricial()
