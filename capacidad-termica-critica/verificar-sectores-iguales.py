"""Identidades exactas de los sectores y comprobación numérica de los límites."""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb, erf, exp, factorial, lgamma, log, log1p, prod, sqrt


def compositions(total, length):
    if length == 1:
        yield (total,)
        return
    for first in range(total+1):
        for rest in compositions(total-first, length-1):
            yield (first, *rest)


def add_to(a, b, factor):
    for key, value in b.items():
        a[key] = a.get(key, 0)+factor*value
        if not a[key]:
            del a[key]


def mul(a, b):
    by_row = defaultdict(list)
    for (j,k), value in b.items():
        by_row[j].append((k,value))
    c = defaultdict(int)
    for (i,j), value in a.items():
        for k, w in by_row[j]:
            c[i,k] += value*w
    return {k:v for k,v in c.items() if v}


def trace(a):
    return sum(v for (i,j),v in a.items() if i == j)


def basis(d,m,n):
    return [(a,b) for a in compositions(m,d) for b in compositions(n,d)]


def contraction(d,m,n,words):
    index={word:i for i,word in enumerate(words)}
    result=defaultdict(int)
    for j,(a,b) in enumerate(words):
        for t in range(d):
            if not a[t] or not b[t]:
                continue
            for k in range(d):
                alpha=list(a)
                beta=list(b)
                alpha[t]-=1
                beta[t]-=1
                alpha[k]+=1
                beta[k]+=1
                result[index[tuple(alpha),tuple(beta)],j]+=a[t]*b[t]
    return dict(result)


def separable(d,m,n,words):
    pref=Q(factorial(m)*factorial(n)*factorial(d-1),factorial(d+m+n-1))
    result={}
    for i,(a,b) in enumerate(words):
        for j,(c,e) in enumerate(words):
            powers=tuple(x+y for x,y in zip(b,c))
            if powers == tuple(x+y for x,y in zip(a,e)):
                result[i,j]=pref*Q(prod(map(factorial,powers)),prod(map(factorial,a+b)))
    return result


def reduce_sector(source, original, reduced, discard1, discard2):
    d=len(original[0][0])
    variants1=list(compositions(discard1,d))
    variants2=list(compositions(discard2,d))
    scale=comb(sum(original[0][0]),discard1)*comb(sum(original[0][1]),discard2)
    index={w:i for i,w in enumerate(reduced)}
    out=defaultdict(Q)
    for (i,j), mass in source.items():
        a,b=original[i]
        c,e=original[j]
        left=[
            (tuple(x-y for x,y in zip(a,l)),tuple(x-y for x,y in zip(c,l)),
             prod(comb(x,y) for x,y in zip(a,l)))
            for l in variants1 if all(z<=min(x,y) for x,y,z in zip(a,c,l))
        ]
        right=[
            (tuple(x-y for x,y in zip(b,l)),tuple(x-y for x,y in zip(e,l)),
             prod(comb(x,y) for x,y in zip(b,l)))
            for l in variants2 if all(z<=min(x,y) for x,y,z in zip(b,e,l))
        ]
        for u,v,p in left:
            for w,z,q in right:
                out[index[u,w],index[v,z]]+=mass*Q(p*q,scale)
    return {k:v for k,v in out.items() if v}


def falling(v,j):
    return prod(range(v-j+1,v+1))


def projectors(d,m,n,words):
    cap=d+m+n-1
    values=[h*(cap-h) for h in range(min(m,n)+1)]
    C=contraction(d,m,n,words)
    I={(i,i):1 for i in range(len(words))}
    results=[]
    for h,value in enumerate(values):
        P=I.copy()
        for k,other in enumerate(values):
            if h!=k:
                delta=Q(1,value-other)
                factor={j:x*delta for j,x in C.items()}
                add_to(factor,I,-other*delta)
                P=mul(P,factor)
        results.append(P)
    return C, I, values, results


def dimension(d,m):
    return comb(d+m-1,m) if m>=0 else 0


def weight(d,m,n,h):
    return Q(factorial(m)*factorial(n)*factorial(d-1),factorial(h)*factorial(d+m+n-1-h))


def transpose_bob(kernel, words):
    index={v:i for i,v in enumerate(words)}
    result={}
    for (i,j), value in kernel.items():
        a,b=words[i]
        c,e=words[j]
        factor=Q(prod(map(factorial,b)),prod(map(factorial,e)))
        result[index[a,e],index[c,b]]=factor*value
    return result


def check_signed_spectrum(d,m,n,u,kernel,normalizer,words):
    state=transpose_bob(kernel,words)
    ell=m+n
    spectrum=[]
    for k in range(min(m,n)+1):
        multiplicity=dimension(d,ell-k)*dimension(d,k)-dimension(d,ell-k+1)*dimension(d,k-1)
        relative=(-u)**k*sum(comb(m-k,j)*comb(n-k,j)*(1+u)**j
                              for j in range(min(m,n)-k+1))
        spectrum.append((multiplicity,relative/normalizer))
    assert sum(mult for mult,v in spectrum)==len(words)
    assert sum(mult*v for mult,v in spectrum)==1
    identity={(i,i):1 for i in range(len(words))}
    poly=identity.copy()
    power=identity
    for k,(_,v) in enumerate(spectrum,1):
        factor=state.copy()
        add_to(factor,identity,-v)
        poly=mul(poly,factor)
        power=mul(power,state)
        assert trace(power)==sum(m*e**k for m,e in spectrum)
    assert not poly
    for k in range(len(spectrum)-1):
        assert spectrum[k][1]*spectrum[k+1][1]<0
        assert abs(spectrum[k+1][1])<=u*abs(spectrum[k][1])


def verify_case(d,m,n,p,q):
    original=basis(d,m,n)
    reduced=basis(d,p,q)
    C,I,c,P=projectors(d,m,n,original)
    _,_,c2,P2=projectors(d,p,q,reduced)
    sigma=separable(d,m,n,original)
    sigma2=separable(d,p,q,reduced)
    assert trace(sigma)==trace(sigma2)==1
    assert reduce_sector(sigma,original,reduced,m-p,n-q)==sigma2
    moments=[trace(sigma),trace(mul(sigma,C)),trace(mul(sigma,mul(C,C)))]
    assert moments==[1,m*n,(m*n)**2+m*n*(d-1)]
    rebuilt={}
    original_prob=[]
    transferred=[]
    for h,M in enumerate(P):
        mult=dimension(d,m-h)*dimension(d,n-h)-dimension(d,m-h-1)*dimension(d,n-h-1)
        assert trace(M)==mult
        mu=weight(d,m,n,h)
        add_to(rebuilt,M,mu)
        original_prob.append(mu*mult)
        transferred.append(reduce_sector(M,original,reduced,m-p,n-q))
    assert rebuilt==sigma

    cprod=0
    reduced_prob=[Q(0)]*len(c2)
    for h,M in enumerate(transferred):
        masses=[weight(d,m,n,h)*trace(mul(M,p2)) for p2 in P2]
        assert all(x>=0 for x in masses) and sum(masses)==original_prob[h]
        assert sum(v*a for v,a in zip(masses,c2))==original_prob[h]*Q(p*q,m*n)*c[h]
        reduced_prob=[x+y for x,y in zip(reduced_prob,masses)]
        cprod+=sum(v*(c[h]-m*n)*(label-p*q) for v,label in zip(masses,c2))
    assert reduced_prob==[weight(d,p,q,j)*trace(P2[j]) for j in range(len(c2))]
    assert cprod == p*q*(d-1)

    # Independently compare the two power expansions at a rational perturbation.
    A=d+m+n-1
    u=Q(3,19)
    kernel={}
    polynomial=I
    for j in range(min(m,n)+1):
        add_to(kernel,polynomial,(1+u)**j/(factorial(j)**2))
        delta=C.copy()
        add_to(delta,I,-j*(A-j))
        polynomial=mul(polynomial,delta)
    normalize=trace(kernel)
    kernel={key:v/normalize for key,v in kernel.items()}
    target={}
    Z=sum(u**j*falling(m,j)*falling(n,j)/(factorial(j)*falling(A,j))
          for j in range(min(m,n)+1))
    for h,M in enumerate(P):
        coeff=sum(u**j*falling(h,j)*falling(A-h,j)/(factorial(j)*falling(A,j))
                  for j in range(h+1))
        add_to(target,M,weight(d,m,n,h)*coeff/Z)
    assert target==kernel
    check_signed_spectrum(d,m,n,u,kernel,normalize,original)
    return (len(original),len(reduced))


def logchoose(a,b):
    return lgamma(a+1)-lgamma(b+1)-lgamma(a-b+1)


def likelihood_polynomial(left,right,total,u):
    term=1.
    value=1.
    lam=u*left*right/total
    for j in range(min(left,right)):
        term*=u*(left-j)*(right-j)/((j+1)*(total-j))
        value+=term
        if j+1>lam and term<=2e-17*value:
            break
    return value


def limit_check(d,m,n,u):
    A=d+m+n-1
    h=range(min(m,n)+1)
    peak=[logchoose(d+m-j-1,m-j)+logchoose(d+n-j-1,n-j)
          -lgamma(j+1)-lgamma(A-j+1)
          +log1p(-((m-j)*(n-j))/((d+m-j-1)*(d+n-j-1))) for j in h]
    v=max(peak)
    weight0=[exp(x-v) for x in peak]
    weight_sum=sum(weight0)
    pi=[x/weight_sum for x in weight0]
    assert abs(sum(p*j*(A-j) for j,p in enumerate(pi))-m*n) < 1e-7*m*n
    volatility=sqrt(m*n*(d-1))
    z=[(j*(A-j)-m*n)/volatility for j in h]
    tau=u*volatility/A
    denominator=likelihood_polynomial(m,n,A,u)
    density=[likelihood_polynomial(j,A-j,A,u)/denominator for j in h]
    assert abs(sum(p*l for p,l in zip(pi,density))-1)<1e-8
    l1=sum(p*abs(l-exp(tau*x-tau*tau/2)) for p,l,x in zip(pi,density,z))
    divergence=sum(p*l*log(l,2) for p,l in zip(pi,density))
    tv=sum(p*abs(l-1) for p,l in zip(pi,density))/2
    return tau,l1,divergence,tau*tau/(2*log(2)),tv,erf(tau/sqrt(8))


if __name__=="__main__":
    for spec in [(2,3,4,2,2),(3,2,3,1,2),(3,3,3,2,1),(3,4,2,2,2)]:
        print("Sector exacto",spec,"dimensiones",verify_case(*spec))
    print("d  coeficiente  error_L1  D_bits  aproxima_D  distancia  aproxima_distancia")
    for d in (32,128,512,2048,8192):
        vals=limit_check(d,d,d,3/sqrt(d))
        print(d,*[f"{v:.8f}" for v in vals])
