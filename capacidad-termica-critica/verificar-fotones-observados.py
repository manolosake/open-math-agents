"""Normalización sectorial exacta y ley numérica de las excitaciones ortogonales."""
from fractions import Fraction
from math import comb, exp, factorial, lgamma, log, log1p, prod, sqrt
from pathlib import Path
import argparse
import runpy

base = runpy.run_path(str(Path(__file__).with_name("verificar-sectores-iguales.py")))


def source(lam, displacement):
    N = displacement + lam**2/(1-lam**2)
    C = displacement + lam/(1-lam**2)
    T = (N+1)**2-C**2
    H = 1-(N+1)/T
    J = C/T
    return T, H, J


def amplitude_square_integral(d, n, lam, displacement):
    rate = 1/displacement+2*(1-lam)
    c = [comb(n,j)*lam**(n-j)*(1-lam)**(2*j)/factorial(j)
         for j in range(n+1)]
    moments = [Fraction(1,1)/rate**d]
    for j in range(2*n):
        moments.append(moments[-1]*(d+j)/rate)
    result = sum(a*b*moments[i+j] for i,a in enumerate(c) for j,b in enumerate(c))
    return (1-lam**2)*result/displacement**d


def latent_probs(d, t, lam, displacement):
    return [
        comb(d+k-2,k)*(1-lam**2)**(d-1)*lam**(2*k)
        * amplitude_square_integral(d,t-k,lam,displacement)
        for k in range(t+1)
    ]


def exact_joint_prob(d, t, lam, displacement):
    T,H,J = source(lam,displacement)
    dims = base["basis"](d,t,t)
    cap, identity, _, _ = base["projectors"](d,t,t,dims)
    A = d+2*t-1
    power = identity
    joint = Fraction(0)
    for j in range(t+1):
        trace_power = base["trace"](power)
        D_t = comb(d+t-1,t)
        assert trace_power == Fraction(D_t**2*base["falling"](t,j)**2,comb(d+j-1,j))
        joint += trace_power*(J/H)**(2*j)/factorial(j)**2
        shift = cap.copy()
        base["add_to"](shift,identity,-j*(A-j))
        power = base["mul"](power,shift)
    return joint*H**(2*t)/T**d


def check_orthogonal_polynomials(d,t):
    A = d+2*t-1
    hs = list(range(t+1))
    mult = []
    for h in hs:
        D = base["dimension"](d,t-h)
        before = base["dimension"](d,t-h-1)
        mult.append(base["weight"](d,t,t,h)*(D**2-before**2))
    values = [
        [
            sum((-1)**(k-j)*comb(k,j)*Fraction(
                base["falling"](h,j)*base["falling"](A-h,j),
                base["falling"](t,j)**2
            ) for j in range(k+1))
            for h in hs
        ]
        for k in hs
    ]
    for k in hs:
        variance = Fraction(factorial(k)**2*comb(d+k-2,k),base["falling"](t,k)**2)
        for ell in hs:
            inner = sum(w*a*b for w,a,b in zip(mult,values[k],values[ell]))
            assert inner == (variance if k==ell else 0)


def all_removed(t, q, k):
    if k>t-q:
        return Fraction(0)
    return Fraction(comb(t-q,k),comb(t,k))


def split_optical_test(d, t, q, k):
    """Suma pesos al dividir una base de Fock entre q y t-q partículas."""
    for orthogonal in base["compositions"](k,d-1):
        occupation = (t-k,*orthogonal)
        weights = []
        pure = Fraction(0)
        denominator = comb(t,q)
        for kept in base["compositions"](q,d):
            if all(a>=b for a,b in zip(occupation,kept)):
                m = Fraction(prod(comb(a,b) for a,b in zip(occupation,kept)),denominator)
                weights.append(m)
                if kept[0]==q:
                    pure = m
        assert sum(weights)==1
        assert pure==all_removed(t,q,k)
        prob = 1-pure
        assert prob<=Fraction(k*q,t)
        if t>=2:
            lower = Fraction(k*q,t)-Fraction(comb(k,2)*q*(q-1),t*(t-1))
            assert lower<=prob


def exact():
    cases = [(2,2,Fraction(0),Fraction(1)),
             (2,3,Fraction(1,11),Fraction(4,5)),
             (3,2,Fraction(1,7),Fraction(3,5)),
             (3,3,Fraction(1,9),Fraction(6,7)),
             (3,3,Fraction(1,17),Fraction(5,4))]
    for d,t,lam,displacement in cases:
        T,H,J=source(lam,displacement)
        rate = 1/displacement+2*(1-lam)
        assert T == displacement*rate/(1-lam**2)
        assert H == (1-lam)**2/rate
        assert J == lam+H
        masses = latent_probs(d,t,lam,displacement)
        p = sum(masses)
        assert p==exact_joint_prob(d,t,lam,displacement)
        check_orthogonal_polynomials(d,t)
        for k in range(t+1):
            for q in range(t+1):
                split_optical_test(d,t,q,k)
        mean = sum(k*v for k,v in enumerate(masses))/p
        print(f"Exacto d={d}, t={t}, lambda={lam}, D={displacement}, "
              f"E[K]={float(mean):.9f}")


def logchoose(n,k):
    return lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1)


def log_sum(a, np):
    peak = np.max(a)
    return float(peak + log(float(np.exp(a-peak).sum())))


def log_integral(d,n,lam,displacement,np):
    rate = 1/displacement+2*(1-lam)
    log_c = np.array([logchoose(n,j)+(n-j)*log(lam)+2*j*log1p(-lam)-lgamma(j+1)
                      for j in range(n+1)])
    log_prod = np.array([lgamma(d+j)-lgamma(d)-(d+j)*log(rate) for j in range(2*n+1)])
    indices = np.arange(n+1)
    entries = log_c[:,None]+log_c[None,:]+log_prod[indices[:,None]+indices[None,:]]
    return log1p(-lam**2)-d*log(displacement)+log_sum(entries,np)


def number_experiment(d,np):
    t = d
    lam = 1/sqrt(d)
    s = 2*lam/(1+lam)
    displacement = 1-1.5*s-lam**2/(1-lam**2)
    T,H,J = source(lam,displacement)
    logs = []
    for k in range(min(22,t)+1):
        weight = logchoose(d+k-2,k)+(d-1)*log1p(-lam**2)+2*k*log(lam)
        logs.append(weight+log_integral(d,t-k,lam,displacement,np))
    dz = np.array([2*logchoose(t,j)-logchoose(d+j-1,j)+2*j*log(J/H)
                   for j in range(t+1)])
    log_mass = -d*log(T)+2*t*log(H)+2*logchoose(d+t-1,t)+log_sum(dz,np)
    norm = log_sum(np.array(logs),np)
    assert abs(norm-log_mass)<7e-8, (d,norm,log_mass)
    p = [exp(x-norm) for x in logs]
    mu = sum(k*v for k,v in enumerate(p))
    q = int(sqrt(d))
    z = sum(v*float(1-all_removed(t,q,k)) for k,v in enumerate(p))
    half = sum(v*float(1-all_removed(t,t//2,k)) for k,v in enumerate(p))
    return mu,z*t/q,half


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solo-exacto",action="store_true")
    args=parser.parse_args()
    exact()
    if not args.solo_exacto:
        import numpy as np
        print("d           E[K]    P(Q_perp>0)/(q/d)       P(Q_perp>0) q=d/2")
        for d in (32,128,512,2048):
            mu, thin, half=number_experiment(d,np)
            print(f"{d:4d}  {mu:12.9f}  {thin:19.9f}  {half:23.9f}")
        print(f"límite 1, 1, {1-exp(-0.5):.9f}")


if __name__ == "__main__":
    main()
