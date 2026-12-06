"""Compara las derivadas polinómicas con matrices de Fock exactas."""
from collections import defaultdict
from fractions import Fraction as Q
from math import factorial, prod
from pathlib import Path
import runpy

BASE = runpy.run_path(str(Path(__file__).with_name("verificar-sectores-iguales.py")))


def add(a, b, scale=1):
    out = a.copy()
    BASE["add_to"](out,b,scale)
    return out


def mul(a,b):
    out = defaultdict(Q)
    for x,v in a.items():
        for y,w in b.items():
            out[tuple(i+j for i,j in zip(x,y))] += v*w
    return {key:v for key,v in out.items() if v}


def diff(poly,j):
    out={}
    for m,v in poly.items():
        if m[j]:
            key=list(m)
            key[j]-=1
            out[tuple(key)] = v*m[j]
    return out


def fock_inner(a,b):
    return sum(v*b.get(key,0)*prod(factorial(n) for n in key)
               for key,v in a.items())


def sphere_inner(a,b,d,n):
    return Q(fock_inner(a,b),prod(range(d,d+n)))


def det(f,g):
    return add(mul(f[0],g[1]),mul(f[1],g[0]),-1)


def vector_mul(p,f):
    return tuple(mul(p,k) for k in f)


def probability(f,g,d,t):
    return sum(sphere_inner(m,m,d,2*t)
               for a in f for b in g for m in (mul(a,b),))


def polynomial_value(f,g,d,t):
    delta = det(f,g)
    deficit = sphere_inner(delta,delta,d,2*t)
    deriv = sum(sphere_inner(det(f,tuple(diff(v,j) for v in g)),
                             det(g,tuple(diff(v,j) for v in f)),d,2*t-1)
                for j in range(d))
    return deficit,deriv+t*t*deficit


def exact_matrix_value(f,g,d,t):
    space = BASE["basis"](d,t,t)
    sigma = BASE["separable"](d,t,t,space)
    C = BASE["contraction"](d,t,t,space)
    R={}
    adj={}
    for j,(a,b) in enumerate(space):
        grain=prod(map(factorial,a+b))
        for i in range(2):
            for l in range(2):
                coef=f[i].get(a,0)*g[l].get(b,0)
                if coef:
                    R[2*i+l,j] = Q(coef*grain,factorial(t))
                    adj[j,2*i+l] = Q(coef,factorial(t))
    W={(0,3):1,(3,0):1,(1,1):-1,(2,2):-1}
    def trace_effect(operator, observable):
        state=BASE["mul"](BASE["mul"](R,operator),adj)
        return BASE["trace"](BASE["mul"](observable,state))
    w0=trace_effect(sigma,W)
    moment=trace_effect(BASE["mul"](sigma,C),W)
    p0=trace_effect(sigma,{(i,i):1 for i in range(4)})
    return -w0,moment-t*t*w0,p0


def term(d, i, n=1):
    a=[0]*d
    a[i]=n
    return {tuple(a):Q(1)}


def run_polynomials():
    for d in (2,3,4):
        x,y = term(d,0),term(d,1)
        p = add(x,y)
        q = add(x,y,Q(-1,3))
        K = (x,y)
        L1 = (x,y)
        L2 = (add(x,y,Q(1,7)),y)
        L3 = (mul(add(x,y),x),mul(add(x,y,Q(3,11)),y))
        F1,F2 = vector_mul(p,K),vector_mul(mul(p,p),K)
        G1,G2,G3 = vector_mul(q,L1),vector_mul(q,L2),vector_mul(q,L3)
        for t,f,g,tag in [(2,F1,G1,"saturado"),(2,F1,G2,"déficit"),(3,F2,G3,"grados distintos")]:
            D,B = polynomial_value(f,g,d,t)
            Qd,Qb,Qp = exact_matrix_value(f,g,d,t)
            assert D==Qd and B==Qb
            assert probability(f,g,d,t)==Qp
            if tag=="saturado":
                assert D==0 and B>0
                # El grado primitivo común es uno.
                assert B <= (d+2*t-1)*Qp
            print(f"d={d}, t={t}, {tag}, D={float(D):.9f}, "
                  f"t sqrt(d-1) beta={float(B):.9f}")
        for h,k,degree in [(p,q,1),(mul(p,q),mul(x,y),2),(p,L3[0],2),(mul(q,q),y,1)]:
            derivatives=[mul(h,diff(k,j)) for j in range(d)]
            hk=mul(h,k)
            assert sum(fock_inner(g,g) for g in derivatives)<=degree*fock_inner(hk,hk)


def inner(u,v):
    return sum(a*b for a,b in zip(u,v))


def derivative_metric(f,changes):
    n=inner(f,f)
    eta=[inner(f,v)/n for v in changes]
    metric=[[inner(u,v)/n-eta[i]*eta[j] for j,v in enumerate(changes)]
            for i,u in enumerate(changes)]
    return metric,eta


def verify_measurement_budget():
    parent=[Q(2,3),Q(3,5)]
    variations=[[Q(1),Q(1,5)],[Q(1,2),Q(-1,3)]]
    operators=[[Q(3,5),Q(4,5)],[Q(4,5),Q(3,5)]]
    metric,eta=derivative_metric(parent,variations)
    averaged=[[Q(0) for _ in eta] for _ in eta]
    classical=[[Q(0) for _ in eta] for _ in eta]
    for op in operators:
        f=[a*b for a,b in zip(parent,op)]
        df=[[a*b for a,b in zip(v,op)] for v in variations]
        sub,lam=derivative_metric(f,df)
        p=inner(f,f)/inner(parent,parent)
        for i in range(len(eta)):
            for j in range(len(eta)):
                averaged[i][j]+=p*sub[i][j]
                classical[i][j]+=p*(lam[i]-eta[i])*(lam[j]-eta[j])
    assert metric==[[a+b for a,b in zip(row1,row2)]
                    for row1,row2 in zip(averaged,classical)]
    print("Identidad matricial de una medición: exacta")


if __name__ == "__main__":
    run_polynomials()
    verify_measurement_budget()
