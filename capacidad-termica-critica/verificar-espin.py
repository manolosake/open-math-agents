"""Ramas de espín y comparación de entropía. Sólo biblioteca estándar."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, exp, log


def choose(n,k):
    return comb(n,k) if 0<=k<=n else 0


def population(n,x):
    q=(1-x)/3
    a=1-q
    out=[]
    for ell in range(n//2+1):
        size=n-2*ell
        mult=choose(n,ell)-choose(n,ell-1)
        mass=mult*sum(a**(n-t)*q**t for t in range(ell,n-ell+1))
        # Simulación sobre n entradas coherentes: multiplicidad por ocupación.
        assert mass==mult*(a*q)**ell*sum(a**(size-k)*q**k for k in range(size+1))
        out.append(mass)
    assert sum(out)==1
    return out


def enumerate_schur():
    # Suma del carácter de todas las representaciones = carácter de R^tensor n.
    checks=0
    for n in range(1,81):
        for k in range(n+1):
            total=sum(choose(n,ell)-choose(n,ell-1)
                      for ell in range(min(k,n-k)+1))
            assert total==comb(n,k)
        for x in (F(0),F(1,288),F(1,4)):
            pop=population(n,x)
            if x==0:
                bad=sum(p for i,p in enumerate(pop) if 2*(n-2*i)>n)
                binom=sum(choose(n,k)*F(1,3)**k*F(2,3)**(n-k)
                          for k in range(n//4+1))
                assert bad<=2*binom
                assert float(bad)<=2*exp(-n/72)
            checks+=1
    return checks


def measured_state():
    # POVM covariante para dos copias. Para la entrada norte v es uniforme [0,1]
    # antes del sesgo y tiene densidad 3v² tras el resultado correspondiente.
    norm=3*F(1,3)
    bloch=3*(2*F(1,4)-F(1,3))
    assert norm==1 and bloch==F(1,2)
    for x in (F(0),F(1,800),F(1,288),F(1,4)):
        alpha=(1+2*x)/3
        assert 0<2*alpha<=1
        assert 2*alpha*bloch==alpha


def convex_remainder():
    # Ejemplo con banderas dependientes del error. Verificar la identidad de
    # perspectiva por suma condicional directa, incluidas las ramas pequeñas.
    def phi(u):
        return u*log(u)-u+1
    count=0
    for n,x in product(range(1,11),(.0005,.003,.09)):
        atoms=[(comb(n,k)*.5**n,(1+x)**k*(1-x)**(n-k),
                ((1+k)/(2+n))**3) for k in range(n+1)]
        mass=sum(p*w for p,z,w in atoms)
        actual=sum(p*w*z for p,z,w in atoms)
        expr=sum(p*w*phi(z) for p,z,w in atoms)-mass*phi(actual/mass)
        direct=sum(p*w*z*log(z*mass/actual) for p,z,w in atoms)
        assert abs(expr-direct)<3e-15
        assert direct<=(n*x)**2*exp(2*n*x)*mass+1e-14
        count+=1
    return count


if __name__=='__main__':
    measured_state()
    print(enumerate_schur(),'leyes de espín, dimensiones y cotas binomiales.')
    print(convex_remainder(),'comparaciones de divergencia condicionada.')
