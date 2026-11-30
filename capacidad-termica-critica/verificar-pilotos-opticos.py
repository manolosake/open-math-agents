"""Retículas de Weyl y recuperación de máscaras en grupos primos."""
from math import erfc, exp, pi, sqrt
from itertools import product
import numpy as np


def masses(d,t):
    h=sqrt(2*pi/d)
    p=np.zeros(d)
    half=1+int(12*sqrt(t)/h)
    for k in range(-half,half+1):
        j=abs(k)
        mass=(erfc((j-.5)*h/sqrt(2*t))-erfc((j+.5)*h/sqrt(2*t)))/2
        p[k%d]+=mass
    assert abs(sum(p)-1)<3e-14
    return p


def check(d,t):
    p=masses(d,t)
    vals=[sum(np.sqrt(p*np.roll(p,k))) for k in range(1,d)]
    a=max(vals)
    h=sqrt(2*pi/d)
    assert a>=exp(-h*h/(8*t))-2e-14
    for j,b in enumerate(vals,start=1):
        tv=.5*sum(abs(p-np.roll(p,j)))
        assert tv*tv<=1-b*b+1e-12
        coeffs=np.fft.fft(p)
        best=max(abs(coeffs[k])*abs(np.sin(pi*k*j/d)) for k in range(1,d))
        assert tv >=best-1e-12
    assert 0.0<d*(1-a)<2.0
    return d-1


def holder(d,r,L):
    # Tres bases disjuntas distintas sobre F_d^2.
    assert r==2 and L in (2,3)
    matrices=[[(1,0),(0,1)],[(1,1),(1,2)],[(1,2),(2,1)]]
    if d==3:
        matrices[2]=[(1,2),(1,0)]
    z=.72
    enumerator=0.
    for u in product(range(d),repeat=2):
        weight=0
        for basis in matrices[:L]:
            weight+=sum(int((a*u[0]+b*u[1])%d!=0) for a,b in basis)
        enumerator+=z**weight
    assert enumerator<=(1+(d-1)*z**L)**r+1e-12
    return d**r


if __name__=="__main__":
    print(sum(check(d,t) for t in (.5,.8,1.) for d in (3,5,11,19,43,97,193)),
          "traslaciones de ruido redondeado.")
    print(sum(holder(d,2,L) for d in (3,5,7,11) for L in (2,3)),
          "palabras en bases sobre cuerpos primos.")
