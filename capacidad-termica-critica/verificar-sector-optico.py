"""Suma de dimensiones y medidas covariantes de número fijo en dos modos."""
from fractions import Fraction
from math import comb, factorial, pi, sqrt
from itertools import product

import numpy as np
from numpy.polynomial.legendre import leggauss


def dimension(modos, fotones):
    return comb(modos+fotones-1, fotones)


def reparto():
    total = 0
    for s in range(2, 13):
        for t, h in product(range(1, s), range(13)):
            d = dimension(s, h)
            ramas = [dimension(t,j)*dimension(s-t,h-j) for j in range(h+1)]
            assert sum(ramas) == d
            # Dos recursos térmicos independientes, condicionados al total h.
            lam = Fraction(3, 7)
            for j, a in enumerate(ramas):
                prob_t = dimension(t,j)*(1-lam)**t*lam**j
                prob_r = dimension(s-t,h-j)*(1-lam)**(s-t)*lam**(h-j)
                assert prob_t*prob_r == Fraction(a,d)*d*(1-lam)**s*lam**h
            total += 1
    return total


def pasivo(u, h):
    """Representación sobre la base |j,h-j>, en orden ascendente."""
    w = np.zeros((h+1,h+1), dtype=complex)
    for j in range(h+1):
        for p, q in product(range(j+1), range(h-j+1)):
            i = p+q
            c = comb(j,p)*comb(h-j,q)*u[0,0]**p*u[1,0]**(j-p)
            c *= u[0,1]**q*u[1,1]**(h-j-q)
            w[i,j] += c*sqrt(factorial(i)*factorial(h-i) /
                              (factorial(j)*factorial(h-j)))
    return w


def probar(h):
    d = h+1
    orbita = np.zeros((d,d),complex)
    medida = np.zeros((d*d,d*d),complex)
    g = 4*h+3
    # La señal entrante está entrelazada con una referencia sin medir.
    coef = np.arange(1,2*d+1,dtype=float).reshape(2,d)
    coef = (coef + 1j*np.flip(coef,axis=1))
    coef /= np.linalg.norm(coef)
    for v0, peso in zip(*leggauss(h+2)):
        v = (1+v0)/2
        for i,j in product(range(g),repeat=2):
            a,b = np.exp(2j*pi*np.array([i,j])/g)
            u = np.array([[a*sqrt(v),b*sqrt(1-v)],
                          [-b.conjugate()*sqrt(1-v),a.conjugate()*sqrt(v)]])
            w = pasivo(u,h)
            assert np.linalg.norm(w.conj().T@w-np.eye(d)) < 2e-13
            p = peso/(2*g*g)
            x = w[:,h//2]
            orbita += p*np.outer(x,x.conj())
            # Bra de Bell con coeficientes conjugados de w / sqrt(d).
            bell = w.ravel()/sqrt(d)
            medida += p*np.outer(bell,bell.conj())*d*d
            # Contracción literal de <Bell(w)| con entrada y par recurso.
            rec = np.einsum('ra,ab,bc->rc', coef, bell.conj().reshape(d,d),
                            np.eye(d)/sqrt(d))
            assert np.linalg.norm(d*rec@w.T-coef)<3e-13
    e1 = np.linalg.norm(d*orbita-np.eye(d))
    e2 = np.linalg.norm(medida-np.eye(d*d))
    assert max(e1,e2) < 5e-13
    return max(e1,e2)


if __name__ == '__main__':
    print(reparto(), 'descomposiciones de dimensiones y leyes térmicas exactas.')
    for h in range(1,5):
        print('h =', h, 'residuo de la normalización', '%.2e' % probar(h))
