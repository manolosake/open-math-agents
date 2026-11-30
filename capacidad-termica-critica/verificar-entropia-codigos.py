"""Entropía de bits revelados y comparadores de un canal residual anisótropo."""
import itertools
from math import comb, log, log2, sqrt
from fractions import Fraction as F
import numpy as np


def entropia(datos):
    return -sum(x*log2(x) for x in datos if x>0)


def subconjuntos(n):
    return range(2**n)


def marginal(p,mask):
    vals={}
    for i,w in enumerate(p):
        idx=i&mask
        vals[idx]=vals.get(idx,0)+w
    return vals


def sampling(n,p,t):
    allm=list(subconjuntos(n))
    h=np.array([entropia(marginal(p,s).values()) for s in allm])
    avg=der=cost=0.
    for s in allm:
        m=s.bit_count()
        prob=t**m*(1-t)**(n-m)
        avg+=prob*h[s]
        der+=prob*(m/t-(n-m)/(1-t))*h[s]
        for i in range(n):
            if not(s>>i & 1):
                cost+=prob*(h[s|(1<<i)]-h[s])
    assert abs(cost-(1-t)*der)<2e-11
    assert cost <= (1-t)/t*avg+1e-11 <= (1-t)/t*h[-1]+2e-11
    return 1


def coherent_pair(x,k):
    p=F(1,6)
    # Traducción exacta a las probabilidades I,X,Y,Z del canal residual.
    w=( (1+x)/2,(1-x)/6,(1-x)/6,(1-x)/6 )
    v=tuple((y-(p/2 if i in (0,3) else 0))/(1-p) for i,y in enumerate(w))
    assert sum(v)==1 and min(v)>=0 and v[1]==v[2]
    q=v[1]+v[2]
    A=1-q
    a=v[0]-v[3]
    assert a-q==6*x/5 and F(1,2)<=q/A<=a/A<=F(4,5)
    def matrix(c):
        u=np.diag([float(A)*(1-k),float(q)*k,float(q)*(1-k),float(A)*k])
        u[0,3]=u[3,0]=float(c)*sqrt(k*(1-k))
        return u
    rho=matrix(a)
    tau=matrix(q)
    assert np.min(np.linalg.eigvalsh(tau.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4))) >= -1e-13
    def logmat(s):
        ev,vs=np.linalg.eigh(s)
        return (vs*np.log2(ev))@vs.T
    div=np.trace(rho@(logmat(rho)-logmat(tau)))
    assert -1e-12 <= div <= 150*float(x*x)*entropia([k,1-k])+1e-12
    return 1


def tipo(n,m,p):
    # Modelo clásico subyacente a dos formas de agrupar el peso de las réplicas.
    joint={}
    for row in itertools.product(range(2**n),repeat=m):
        w=F(1)
        for k in row:
            w*=p[k]
        counts=tuple(sum((k>>i)&1 for k in row) for i in range(n))
        joint[counts]=joint.get(counts,F(0))+w
    assert sum(joint.values())==1
    for i in range(n):
        kappa=sum(p[j] for j in range(2**n) if (j>>i)&1)
        for h in range(m+1):
            mr=sum(v for j,v in joint.items() if j[i]==h)
            assert mr==comb(m,h)*kappa**h*(1-kappa)**(m-h)
    return 1


if __name__=='__main__':
    rng=np.random.default_rng(20261130)
    tests=0
    for n in (2,3,4,5,6):
        for i in range(3):
            p=rng.random(2**n)
            if i: p[np.arange(len(p))%(i+2)!=0]=0
            p=p/p.sum()
            for t in (1/6,1/3,.7):
                tests+=sampling(n,p,t)
    print(tests,'identidades de muestreo de entropía.')
    print(sum(coherent_pair(x,k) for x in (F(1,200),F(1,16),F(1,8))
              for k in (.001,.04,.15,.35,.5,.7,.95)),
          'comparaciones contra matrices separables.')
    count=0
    for n in (2,3):
        pp=[F(i+1,2**n*(2**n+1)//2) for i in range(2**n)]
        for m in (1,2,3):
            count+=tipo(n,m,pp)
    print(count,'leyes exactas de tipos multicoordenada.')
