"""Filtro local sobre el doble singlete de cuatro qubits, con fracciones exactas."""
from fractions import Fraction as F
from itertools import product

# Vectores enteros en la base computacional. Sus normas son 2 y sqrt(12).
v0={5:1,6:-1,9:-1,10:1}
v1={3:2,12:2,5:-1,6:-1,9:-1,10:-1}


def prod(u,v,mask,phase):
    return sum(value*u.get(i^mask,0)*(-1)**bin(i&phase).count("1")
               for i,value in v.items())


def clase(etiq):
    mask = sum((k&1)<<i for i,k in enumerate(etiq))
    phase = sum((k>>1)<<i for i,k in enumerate(etiq))
    a=F(prod(v0,v0,mask,phase),4)
    b=F(prod(v1,v1,mask,phase),12)
    c=prod(v0,v1,mask,phase)
    d=prod(v1,v0,mask,phase)
    return [(a+b)**2,F((c+d)**2,48),(a-b)**2,F((c-d)**2,48)]


def pesos(x,z=(F(1,3),)*3):
    p=[(1+x)/2]+[(1-x)*v/2 for v in z]
    acumulados=[F(0)]*4
    for e in product(range(4),repeat=4):
        w=F(1,32)
        for j in e:
            w*=p[j]
        for j,v in enumerate(clase(e)):
            acumulados[j]+=w*v
    return acumulados


def derivada_en_cero(z):
    # Fórmula centrada que es exacta para polinomios de grado <=4.
    h=F(1,17)
    vals=[pesos(k*h,z) for k in (-2,-1,1,2)]
    return [sum(c*arr[i] for c,arr in zip((1,-8,8,-1),vals))/(12*h) for i in range(4)]


if __name__=="__main__":
    from math import log
    for z in [(F(1,3),)*3, (F(1,7),F(2,7),F(4,7))]:
        q=pesos(F(0),z)
        dp=derivada_en_cero(z)
        p=sum(q)
        g=(2*dp[0]-sum(dp))/p
        assert 2*q[0]==p
        assert pesos(F(1),z)==[F(1,8),0,0,0]
        print("proporciones de entrada",z,"masa",p,"Bell condicional",tuple(a/p for a in q))
        # Alicia usa la órbita de Pauli como POVM completo y envía su resultado.
        # Los isotrópicos y todos los Bell-diagonales son covariantes bilateralmente.
        P=8*p
        print("ganancia",g,"éxito con la órbita",P)
        if z==(F(1,3),)*3:
            assert P==F(13,81) and g==F(24,13)
            print("exponente de repetir con isotropización",log(float(4/P))/log(float(g)))
