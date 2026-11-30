"""Compara el filtro óptico en las bases de Fock y de estados coherentes."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, prod

def peso(k,m):
    return prod(F(k-i,k) for i in range(m)) if m<=k else F(0)

def integral(N,k,j):
    """E[exp(-2r)(1+r/k)^j], con r exponencial de media N."""
    return sum(F(comb(j,i)*factorial(i),k**i)*N**i/(1+2*N)**(i+1)
               for i in range(j+1))

def filtro(N,k,C):
    """Éxito conjunto, exceso total y sus derivadas respecto de u=C²-N²."""
    u=C*C-N*N
    T=1+2*N-u
    H=(N-u)/T
    J=C/T
    @lru_cache(None)
    def monomio(a,b):
        x=H**a*J**b/T
        deriv=x*((1+a+b)/T-a/(N-u)+b/(2*C*C))
        return x,deriv
    p=dp=e=de=F(0)
    for m in range(k+1):
        for n in range(k+1):
            pesos=peso(k,m)*peso(k,n)
            diag=ddiag=coh=dcoh=F(0)
            for i in range(min(m,n)+1):
                coef=comb(m,i)*comb(n,i)
                v,d=monomio(m+n-2*i,2*i)
                diag+=coef*v
                ddiag+=coef*d
                if m<k and n<k:
                    v,d=monomio(m+n-2*i,2*i+1)
                    amp=F(coef*(m+1)*(n+1),i+1)
                    coh+=amp*v
                    dcoh+=amp*d
            perdida=F(m+n)-F(2*m*n,k)
            salto=2*(1-F(m,k))*(1-F(n,k))
            p+=pesos*diag
            dp+=pesos*ddiag
            e+=pesos*(salto*coh-perdida*diag)
            de+=pesos*(salto*dcoh-perdida*ddiag)
    return p,e,dp,de

if __name__=="__main__":
    for N in (F(1,2),F(1),F(3)):
        for k in (1,2,3,4,6,8):
            p,e,dp,de=filtro(N,k,N)
            assert e==0 and p==integral(N,k,2*k)
            assert de==integral(N,k,2*k-2)/N
            assert 0<p<=1 and 0<de<=1/N
            if N==1 and k in (1,2,4,8):
                print("k =",k,"p =",float(p),"derivada total =",float(de),
                      "derivada por par retenido =",float(de/(k*p)))
    assert filtro(F(1),1,F(1))[:2]==(F(17,27),0)
    assert filtro(F(1),1,F(1))[3]==F(1,3)
    for N,C in [(F(1),F(101,100)),(F(1,2),F(3,5))]:
        for k in (2,4,8):
            p,e,_,_=filtro(N,k,C)
            assert 0<e and 0<p<=1 and 1-p<=2*N*N/k
    print("Núcleo de Fock, integrales, derivadas y dos estados entrelazados comprobados.")
