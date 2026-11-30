"""Programación dinámica exacta para dos pares retenidos y sondas frescas.

El rendimiento impreso es la derivada del exceso positivo ponderado por
probabilidad a tamaño fijo, para el instrumento de la sección 11.
"""
from functools import lru_cache
from fractions import Fraction
import argparse


def paridad(a,b):
    return (((a&(b>>1))^(b&(a>>1)))&5).bit_count()%2


E = range(16)
P = range(1,16)
grupos = {g:tuple(tuple(i for i in E if i<(i^g) and paridad(i,g)==s)
                      for s in (0,1)) for g in P}
acierto = {g:tuple(paridad(i,g) for i in E) for g in P}


@lru_cache(90000)
def terminal(p,d):
    best=0
    for g in P:
        val=0
        for reps in grupos[g]:
            q=[p[i]+p[i^g] for i in reps]
            h=[d[i]+d[i^g] for i in reps]
            mass=sum(q)
            top=max(q)
            assert 2*top<=mass
            if 2*top==mass:
                val+=max(0,2*max(b for a,b in zip(q,h) if a==top)-sum(h))
        best=max(best,val)
    return best


def medir(p,d,g,s):
    xs=acierto[g]
    q=tuple((3 if xs[i]==s else 1)*p[i]+p[i^g] for i in E)
    h=tuple((3*(d[i]+p[i]) if xs[i]==s else d[i]-p[i])
            +d[i^g]-p[i^g] for i in E)
    return q,h


@lru_cache(60000)
def decidir(p,d,k):
    cur=terminal(p,d)*6**k
    if k==0:return cur
    for g in P:
        cur=max(cur,sum(decidir(*medir(p,d,g,signo),k-1) for signo in (0,1)))
    return cur


def ejemplo(n):
    factor=[3,1,1,1]
    p=tuple(factor[i%4]*factor[i//4] for i in E)
    d=tuple(p[i]*(2*((i%4==0)+(i//4==0))-2) for i in E)
    return Fraction(decidir(p,d,n-2),6**n)


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--maximo",type=int,default=5,choices=range(2,8))
    for n in range(2,cli.parse_args().maximo+1):
        v=ejemplo(n)
        print(n,v,float(v),flush=True)
