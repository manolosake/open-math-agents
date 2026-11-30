"""Contrastes de Hilbert y gaussianos independientes. Requiere NumPy."""
from cmath import exp as cexp
from fractions import Fraction
from itertools import product
from math import erf, exp, floor, log, pi, prod, sqrt
from pathlib import Path
from runpy import run_path

import numpy as np
from numpy.polynomial.legendre import leggauss


def bell(d):
    v = np.eye(d).ravel() / sqrt(d)
    return np.outer(v, v)


def comprobar_operadores():
    pesos = run_path(str(Path(__file__).with_name("verificar-dilucion.py")))["pesos"]
    for d, dims, xs in [(2, (2, 3, 2), [(1, 7), (1, 6), (1, 5)]),
                        (3, (3, 4), [(2, 5), (1, 3)])]:
        xs = [Fraction(*x) for x in xs]
        ws, _, y = pesos(d, xs)
        phi = bell(d)
        f = float((1+y)/d)
        rho = f*phi + (1-f)*(np.eye(d*d)-phi)/(d*d-1)
        local = [[np.eye(a*a)-bell(a), bell(a)] for a in dims]
        asignaciones = {}
        for t in ws:
            asignaciones[t] = [np.ravel_multi_index(
                tuple((v*a+w) if i in t else 0 for i,a in enumerate(dims)),
                tuple(a*a for a in dims)) for v,w in product(range(d), repeat=2)]
        for pattern in product((0,1), repeat=len(dims)):
            projector = np.ones((1,1))
            for site, bit in enumerate(pattern):
                projector = np.kron(projector, local[site][bit])
            actual = 0.
            for t, wt in ws.items():
                indices = asignaciones[t]
                actual += float(wt)*np.einsum("ij,ji", rho, projector[np.ix_(indices,indices)])
            expected = prod(float((1+x)/a if bit else 1-(1+x)/a)
                            for bit,x,a in zip(pattern,xs,dims))
            assert abs(actual-expected)<3e-15, (pattern,actual,expected)


class Reticula:
    def __init__(self, aspecto, gamma):
        self.a = sqrt(pi*aspecto)
        self.b = pi/self.a
        self.gamma = gamma
        self.aspecto = aspecto

    def suma(self, escala, xi, w=0., s=0.):
        # Suma vertical real y suma de Poisson en la coordenada horizontal.
        a, b = escala*self.a, escala*self.b
        w, s = np.broadcast_arrays(w, s)
        out = np.zeros_like(w, dtype=float)
        for m in range(-9,10):
            horizontal = np.ones_like(out)
            for k in range(1,10):
                frecuencia = 2*pi*k/b
                horizontal += 2*exp(-.5*xi*frecuencia**2)*np.cos(frecuencia*(w-m*self.gamma*b))
            out += np.exp(-.5*(s-m*a)**2/xi)*horizontal
        return out*sqrt(2*pi*xi)/b

    def puntos(self, escala):
        u,v = np.mgrid[-19:20,-15:16]
        return escala*self.b*(u+self.gamma*v), escala*self.a*v

    def directa(self, escala, xi, w=0., s=0.):
        x,y = self.puntos(escala)
        return np.exp(-((x-w)**2+(y-s)**2)/(2*xi)).sum()

    def jacobi(self, w, s):
        kap = self.a**2+1j*pi*self.gamma
        z = self.a*(s+1j*w)
        B = sum((-1)**j*cexp(-kap*(j+.5)**2+(j+.5)*z) for j in range(-13,14))
        return sqrt(2*pi)/self.b * exp(-s*s/2)*abs(B)**2

    def theta0_y_g(self):
        x,y = self.puntos(2)
        r2 = x*x+y*y
        pesos = np.exp(-r2/2)
        return self.directa(1,1), 1-(pesos*r2).sum()/pesos.sum()

    def coeficientes(self):
        theta,g = self.theta0_y_g()
        k1 = theta*g*g/(6*log(2))
        tau = self.gamma+1j*self.aspecto
        eta = abs(cexp(1j*pi*tau/12)*prod(
            1-cexp(2j*pi*j*tau) for j in range(1,26)))
        k2 = 4*pi*pi/(3*log(2)*theta)*(sqrt(self.aspecto)*eta**2)**6
        assert abs(k1-k2)<1e-14
        return theta,k1

    def corregido(self, w,s,xi):
        return 2*self.suma(2,xi,w,s)/self.suma(1,xi,w,s)-1

    def regla_suave(self, xi, t):
        uv=(np.arange(72)+.5)/72-.5
        u,v=np.meshgrid(uv,uv)
        w,s=self.b*(u+self.gamma*v),self.a*v
        norm=self.suma(1,t)
        pref=pi/(2*pi*xi*norm)
        p=pref*np.mean(self.suma(1,xi,w,s)*self.suma(1,t,w,s))
        pf=0.
        for i,j in product((0,1),repeat=2):
            x=w+self.b*(i+self.gamma*j)
            y=s+self.a*j
            pf+=pref*np.mean(self.suma(2,xi,x,y)*self.suma(2,t,x,y))
        factor=t/(xi+t)/norm
        assert abs(p-factor*self.suma(1,xi+t))<4e-13
        assert abs(pf-factor*self.suma(2,xi+t))<4e-13

    def integrar_en_disco(self, delta):
        # Coordenadas polares físicas. Se localiza primero la frontera X=0.
        theta=2*pi*np.arange(64)/64
        c, s=np.cos(theta),np.sin(theta)
        hi=np.full(64,2.4*sqrt(delta))
        lo=np.zeros(64)
        xi=1-delta
        assert np.all(self.corregido(hi*c,hi*s,xi)<0)
        for _ in range(42):
            r=(hi+lo)/2
            bueno=self.corregido(r*c,r*s,xi)>0
            lo=np.where(bueno,r,lo)
            hi=np.where(bueno,hi,r)
        nodos,pesos=leggauss(44)
        radio=(nodos[:,None]+1)*lo/2
        x,y=radio*c,radio*s
        den=self.suma(1,xi,x,y)
        exceso=2*self.suma(2,xi,x,y)/den-1
        er=((1+exceso)*np.log1p(exceso)+(1-exceso)*np.log1p(-exceso))/(2*log(2))
        measure=den/(2*pi*xi)*radio*(lo/2)*pesos[:,None]*2*pi/len(theta)
        return measure.sum(),(measure*er).sum()


def main():
    comprobar_operadores()
    rng=np.random.default_rng(381947)
    for aspecto,gama in [(sqrt(3)/2,.5),(1.,0.),(1.4,.32),(2.,.3),(4.,-.48)]:
        red=Reticula(aspecto,gama)
        theta,k=red.coeficientes()
        for xi in (.82,1.,1.17):
            assert abs(red.suma(1,xi)-2*xi*red.suma(2,1/xi))<1e-13
            central=red.suma(2,xi)/red.suma(1,xi)
            for _ in range(8):
                w,s=rng.uniform(-red.b,red.b),rng.uniform(-red.a,red.a)
                assert abs(red.suma(1,xi,w,s)-red.directa(1,xi,w,s))<2e-14
                assert red.suma(2,xi,w,s)/red.suma(1,xi,w,s)<=central+1e-13
                assert abs(red.jacobi(w,s)-(red.directa(1,1,w,s)-2*red.directa(2,1,w,s)))<2e-14
        red.regla_suave(.92,.14)
        red.regla_suave(.78,.24)
        filas=[]
        for delta in (1/32,1/128,1/512):
            p,er=red.integrar_en_disco(delta)
            filas.append((p/delta,er/delta**3))
        assert abs(filas[-1][0]/theta-1)<.012
        assert abs(filas[-1][1]/k-1)<.025
        print(f"t={aspecto:.8f} cizalla={gama:+.2f}  K={k:.10f}  "
              f"E_R/delta^3="+", ".join(f"{r[1]:.8f}" for r in filas))
    for d in (3,5,19,35):
        h=sqrt(2*pi/d);xi=.9
        p=np.zeros(d)
        for j in range(-200,201):
            p[j%d]+=(erf((j+.5)*h/sqrt(2*xi))-erf((j-.5)*h/sqrt(2*xi)))/2
        assert abs(p.sum()-1)<1e-14 and np.all(p>=0)
        assert max(abs(p[j]-p[-j]) for j in range(d))<2e-14
        assert abs(np.outer(p,p).sum()-1)<1e-14
    print("Operadores de Hilbert, Poisson, Jacobi, aceptación y probabilidades de Weyl comprobados.")


if __name__ == "__main__":
    main()
