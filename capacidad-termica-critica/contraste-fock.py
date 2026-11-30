"""Comprueba los momentos mediante el operador en la base de números de fotones.
Requiere NumPy. La tolerancia física es la probabilidad de rebasar el corte.
"""
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from itertools import permutations, product
from math import factorial, sqrt
from pathlib import Path
import numpy as np

spec = spec_from_file_location("momentos", Path(__file__).with_name("verificar-permutaciones.py"))
m = module_from_spec(spec)
spec.loader.exec_module(m)


def densidad(d,N,u):
    T = 1+2*N-u
    H, J = (N-u)/T, sqrt(N*N+u)/T
    matriz = np.zeros((d,d,d,d))
    for a,b,c,e in product(range(d),repeat=4):
        for l in range(min(a,b)+1):
            i, j = a-l, b-l
            k = c-i
            if k < 0 or j+k != e:
                continue
            base = factorial(i)*factorial(j)*factorial(k)*factorial(l)
            coef = sqrt(factorial(a)*factorial(b)*factorial(c)*factorial(e))
            matriz[a,b,c,e] += coef*H**(i+j)*J**(k+l)/(T*base)
    return matriz


def momento(rho,p,q):
    n = len(p)
    argumentos = []
    for i in range(n):
        argumentos.extend([rho,[i,n+i,p[i],n+q[i]]])
    return np.einsum(*argumentos,[],optimize=True)


def probar():
    d=6
    N=F(1,4)
    for u in [F(-1,32),F(0),F(1,16),F(1,4)]:
        rho = densidad(d,float(N),float(u))
        assert np.linalg.eigvalsh(rho.reshape(d*d,d*d))[0] > -1e-12
        assert abs(rho[0,0,1,1]-sqrt(float(N*N+u))/(1+2*float(N)-float(u))**2)<1e-12
        for n in [1,2,3,4]:
            pruebas=0
            error_max=0.
            for p,q in product(permutations(range(n)),repeat=2):
                exacto = F(1)/m.denominador(p,q,N,u)
                error = abs(momento(rho,p,q)-float(exacto))
                limite = float(2*n*(N/(1+N))**d)
                assert error <= limite+1e-12, (n,p,q,exacto,error,limite)
                error_max = max(error,error_max)
                pruebas += 1
            print("u =",u,"n =",n,"comparaciones",pruebas,
                  "error máximo %.3g, cota %.3g" % (error_max,limite))
    for j in range(2,9):
        n=j
        p=tuple(list(range(1,n))+[0])
        q=tuple(reversed(range(n)))
        ojos=np.eye(n)
        P,Q=ojos[:,p],ojos[:,q]
        # Esta representación usa la inversa de ambas convenciones de índices.
        for z in [.3j,-.2+.3j,.4-.5j]:
            A=ojos+(2*ojos-P-Q.T)-z*(ojos-Q.T)@(ojos-P)
            assert abs(np.linalg.det(A))>=1-1e-10


if __name__=="__main__":
    probar()
