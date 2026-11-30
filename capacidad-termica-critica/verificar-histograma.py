"""Polinomios exactos del conteo. --hilbert añade matrices con NumPy."""
from fractions import Fraction as F
from itertools import product
from math import comb
import sys


def coef(n, j, k):
    # Coeficiente de z^k en (1+z)^(n-j) (3z-1)^j.
    return sum(comb(n-j, k-i)*comb(j, i)*3**i*(-1)**(j-i)
               for i in range(max(0, k-n+j), min(j, k)+1))


def rango(filas):
    a = [list(map(F, fila)) for fila in filas]
    if not a:
        return 0
    r = 0
    for j in range(len(a[0])):
        pivote = next((i for i in range(r, len(a)) if a[i][j]), None)
        if pivote is None:
            continue
        a[r], a[pivote] = a[pivote], a[r]
        v = a[r][j]
        a[r] = [x/v for x in a[r]]
        for i in range(r+1, len(a)):
            c = a[i][j]
            a[i] = [y-c*x for y, x in zip(a[i], a[r])]
        r += 1
    return r


def exacto():
    num, intervalos = 0, 0
    for n in range(1, 13):
        for d in range(n+1):
            for k in range(n+1):
                tr_fisica = (comb(n, d)*2**d*comb(n-d, k-d) if k >= d else 0)
                tr_parcial = sum(
                    F(comb(n, j)*3**(n-j)*comb(n-j, d-j), 2**n)
                    * F(2, 3)**(n-d)*F(1, 3)**(d-j)*coef(n, j, k)
                    for j in range(d+1))
                assert tr_parcial == tr_fisica
                num += 1
        for h in range(n+1):
            for l in range(h+1):
                matriz = [[coef(n, j, k) for j in range(h+1)] for k in range(l)]
                assert h+1-rango(matriz) == h-l+1
                intervalos += 1
    print(f'{num} coeficientes de conteo y {intervalos} espacios de polinomios (fracciones).')


def hilbert():
    import numpy as np
    from functools import reduce
    kron = lambda ops: reduce(np.kron, ops)
    phi = np.array([1, 0, 0, 1.0])/np.sqrt(2)
    bell = np.outer(phi, phi)
    eye = np.eye(4)
    coincidir = (eye+2*bell)/3
    efectos = (coincidir, eye-coincidir)
    for n in (1, 2, 3):
        # Orden por sitio A1,B1,...,An,Bn, en el bra y en el ket.
        perm = list(range(4*n))
        for i in range(n):
            b = 2*i+1
            perm[b], perm[b+2*n] = perm[b+2*n], perm[b]
        for d in range(n+1):
            hd = sum(kron([efectos[i] for i in y])
                     for y in product(range(2), repeat=n) if sum(y) == d)
            ht = hd.reshape([2]*(4*n)).transpose(perm).reshape(4**n, 4**n)
            esp = []
            for j in range(n+1):
                ev = comb(n-j, d-j)*(2/3)**(n-d)*(1/3)**(d-j) if j <= d else 0
                esp.extend([ev]*(comb(n, j)*3**(n-j)))
            assert np.allclose(np.linalg.eigvalsh(ht), sorted(esp), atol=2e-13)
            for x in [-.5, 0., .13, .79]:
                rho = (1+x)*bell/2+(1-x)*(eye-bell)/6
                q = (1-x)/3
                assert np.isclose(np.trace(hd@kron([rho]*n)), comb(n, d)*q**d*(1-q)**(n-d))
    for t in (2, 3, 4):
        d = 2**t
        v = np.eye(d).flatten()/np.sqrt(d)
        e = np.zeros(d*d)
        ls = np.zeros((d*d, d//2))
        for j in range(d//2):
            for a in (2*j, 2*j+1):
                for b in (2*j, 2*j+1):
                    e[d*a+b] = 1
                ls[d*a+a, j] = 1/np.sqrt(2)
        tr, hv = sum(e), np.dot(e*v, v)
        tr_b, hv_b = np.linalg.norm(ls)**2, np.linalg.norm(ls.T@v)**2
        for h in (0, .19, .5, 1):
            p = h*hv+(1-h)*(tr-hv)/(d*d-1)
            f = h*hv_b+(1-h)*(tr_b-hv_b)/(d*d-1)
            assert np.isclose(p, (2*d-1+h*d*(d-2))/(d*d-1))
            assert np.isclose(2*f-p, (d*h-1)/(d-1))
    print('Matrices de Hilbert verificadas para el conteo y el filtro qubit.')


if __name__ == '__main__':
    exacto()
    if '--hilbert' in sys.argv:
        hilbert()
