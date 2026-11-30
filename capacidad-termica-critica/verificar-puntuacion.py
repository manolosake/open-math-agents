"""Comprueba la derivada logarítmica simétrica en la base de Fock sin truncar."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial

@lru_cache(None)
def nucleo(N,m,n,p,q):
    """Coeficiente de Bargmann de la densidad y de su derivada en u=0."""
    if min(m,n,p,q)<0 or m-n!=p-q:
        return F(0),F(0)
    T=1+2*N
    H=J=N/T
    masa=der=F(0)
    for k in range(min(m,n)+1):
        i,j=m-k,n-k
        l=p-i
        if l<0:
            continue
        a,b=i+j,k+l
        peso=H**a*J**b/(T*factorial(i)*factorial(j)*factorial(k)*factorial(l))
        masa+=peso
        der+=peso*((1+a+b)/T-a/N+b/(2*N*N))
    return masa,der

def anticomutador(N,m,n,p,q):
    def entrada(m,n,p,q):
        return nucleo(N,m,n,p,q)[0]
    izq=(m+1)*(n+1)*entrada(m+1,n+1,p,q)+entrada(m-1,n-1,p,q)
    der=(p+1)*(q+1)*entrada(m,n,p+1,q+1)+entrada(m,n,p-1,q-1)
    return (izq+der-(m+n+p+q)*entrada(m,n,p,q))/(2*N)

if __name__=="__main__":
    total=0
    for N in (F(1,4),F(1),F(3,2),F(4)):
        for m,n,p,q in product(range(6),repeat=4):
            assert nucleo(N,m,n,p,q)[1]==anticomutador(N,m,n,p,q)
            total+=1
    print(total,"coeficientes de Fock del anticomutador comprobados exactamente.")
