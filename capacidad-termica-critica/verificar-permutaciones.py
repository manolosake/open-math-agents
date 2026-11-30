"""Momentos gaussianos y primer par de qubits extraído sólo con permutaciones.
Python 3.9 o superior. Aritmética exacta. El contraste en la base de Fock
se encuentra en contraste-fock.py y utiliza NumPy.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from math import factorial


def componer(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def inv(p):
    return tuple(p.index(i) for i in range(len(p)))


def signo(p):
    return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))


def det(a):
    n = len(a)
    a = [list(map(F,fila)) for fila in a]
    valor = F(1)
    for i in range(n):
        j = next((r for r in range(i,n) if a[r][i]),None)
        if j is None:
            return F(0)
        if i != j:
            a[i],a[j] = a[j],a[i]
            valor = -valor
        pivote = a[i][i]
        valor *= pivote
        for r in range(i+1,n):
            b = a[r][i]/pivote
            for c in range(i+1,n):
                a[r][c] -= b*a[i][c]
    return valor


def denominador(p,q,N,u):
    # I+N(2I-P-Q^t)-u(I-Q^t)(I-P), p y q indican el destino de cada columna.
    n = len(p)
    a = [[F(0) for j in range(n)] for i in range(n)]
    qt = inv(q)
    for j in range(n):
        a[j][j] += 1+2*N-u
        a[p[j]][j] += u-N
        a[qt[j]][j] += u-N
        a[qt[p[j]]][j] -= u
    return det(a)


def reducir(a):
    a = list(map(F,a))
    while len(a)>1 and not a[-1]:
        a.pop()
    return a


def suma(a,b):
    return reducir([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                    for i in range(max(len(a),len(b)))])


def escala(a,c):
    return reducir([c*v for v in a])


def prodpol(a,b):
    c = [F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return reducir(c)


def dividir(a,b):
    a = reducir(a)
    coc = [F(0)]*max(1,len(a)-len(b)+1)
    while a!=[0] and len(a)>=len(b):
        i = len(a)-len(b)
        c = a[-1]/b[-1]
        coc[i] = c
        a = suma(a,[0]*i+escala(b,-c))
    return reducir(coc),a


def mcd(a,b):
    while b!=[0]:
        a,b=b,dividir(a,b)[1]
    return escala(a,1/a[-1])


def fraccion(a,b):
    g = mcd(a,b)
    a,r = dividir(a,g)
    b,s = dividir(b,g)
    assert r==s==[0]
    return escala(a,1/b[0]),escala(b,1/b[0])


def evaluar(a,x):
    v = 0
    for c in reversed(a):
        v = v*x+c
    return v


def denominador_polinomio(p,q,N):
    n = len(p)
    valores = [denominador(p,q,N,F(t)) for t in range(n+1)]
    pol,termino=[F(0)],[F(1)]
    for k in range(n+1):
        pol = suma(pol,escala(termino,valores[0]/factorial(k)))
        valores = [b-a for a,b in zip(valores,valores[1:])]
        termino = prodpol(termino,[-k,1])
    assert evaluar(pol,F(1,7)) == denominador(p,q,N,F(1,7))
    return pol


G = list(permutations(range(3)))
def chi(p):
    return sum(i==j for i,j in enumerate(p))-1


@lru_cache(None)
def sector_tres(N,modo):
    cuenta = defaultdict(F)
    for p,q in product(G,repeat=2):
        for h in ([G[0]] if modo=="masa" else G):
            # Proyector central estándar en cada lado; luego el proyector
            # trivial o de signo para la acción diagonal en estándar x estándar.
            c = F(chi(p)*chi(q),9)
            if modo!="masa":
                c *= F(signo(h) if modo=="signo" else 1,6)
            P,Q = componer(p,h),componer(q,h)
            cuenta[tuple(denominador_polinomio(P,Q,N))] += c
    a,b=[F(0)],[F(1)]
    for den,c in cuenta.items():
        if c:
            a,b = fraccion(suma(prodpol(a,den),escala(b,c)),prodpol(b,den))
    return a,b


def contraste(N,modo="trivial"):
    a,b=sector_tres(N,"masa")
    c,d=sector_tres(N,modo)
    return fraccion(suma(escala(prodpol(c,b),2),escala(prodpol(a,d),-1)),prodpol(b,d))


def coef_enteros(a):
    from math import gcd,lcm
    den=lcm(*(v.denominator for v in a))
    enteros=[int(v*den) for v in a]
    g=gcd(*enteros)
    return [v//g for v in enteros],F(g,den)


if __name__=="__main__":
    for modo in ("masa","trivial","signo"):
        a,b=sector_tres(F(1),modo)
        print(modo,"en el umbral",a[0]/b[0])
    a,b=contraste(F(1))
    print("polinomios del contraste",coef_enteros(a),coef_enteros(b))
    for u in [F(0),F(1,10),F(1,3),F(1,2),F(3,4),F(1)]:
        def valor(modo):
            c,d=sector_tres(F(1),modo)
            return evaluar(c,u)/evaluar(d,u)
        print(u,"P",valor("masa"),"F",valor("trivial")/valor("masa"),"F_y",valor("signo")/valor("masa"))
