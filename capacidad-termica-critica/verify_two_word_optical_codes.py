"""Verify photon occupation codes, PPT comparison channels and recurrence tests.

Python 3 and NumPy. The finite combinatorial inequalities are checked over
rationals. Density matrices are rebuilt independently from Gaussian channel
Kraus operators truncated only at the reported output cutoff.
"""
from fractions import Fraction
from itertools import product
from math import comb, exp, factorial, fsum, log, log1p, prod, sqrt
import numpy as np


def choose(n, j):
    return comb(n, j) if 0 <= j <= n else 0


def G(n, m, a):
    return sum(comb(n,j)*comb(m,j)*a**j for j in range(min(n,m)+1))


def diagonal(n, m, t):
    return t**(n+m) * G(n,m,1/(t*t)) / (1+t)**(1+n+m)


def hyper(N, p, q, lam):
    return sum(choose(p,j)*choose(N-p,q-j)*lam**j for j in range(min(p,q)+1))/comb(N,q)


def cross(n, m, s, t):
    """Coherence for (n+s,n) going to (m+s,m)."""
    norm = sqrt(factorial(n+s)/factorial(n)*factorial(m+s)/factorial(m))
    g = 1+t
    return norm*sum(comb(n,j)*comb(m,j)*factorial(j)/factorial(j+s)
                    *t**(n+m-2*j) for j in range(min(n,m)+1))/g**(n+m+s+1)


def kraus_entry(n, m, lost, t):
    mid = n-lost
    if mid < 0 or mid > m:
        return 0.
    added = m-mid
    return sqrt(comb(n,lost)*comb(m,added)*t**(lost+added)/(1+t)**(n+m+1))


def choi_entries(x, y, output_levels, t):
    """Each contiguous block is one logical input basis state."""
    words = list(product(range(output_levels),repeat=len(x)))
    W = len(words)
    C = np.zeros((2*W,2*W))
    for i,w in enumerate(words):
        for a,v in enumerate([x,y]):
            C[a*W+i,a*W+i] = prod(sum(kraus_entry(n,m,l,t)**2 for l in range(n+1))
                                  for n,m in zip(v,w)) / 2
        other = tuple(wj+yj-xj for wj,yj,xj in zip(w,y,x))
        if other not in words:
            continue
        j = words.index(other)
        c = 1.
        for n1,n2,m1,m2 in zip(x,y,w,other):
            c *= sum(kraus_entry(n1,m1,l,t)*kraus_entry(n2,m2,l,t)
                     for l in range(min(n1,n2)+1))
        C[i,W+j] = C[W+j,i] = c/2
    return words,C


def clipped(C):
    W = len(C)//2
    P = C.copy()
    for i in range(W):
        for j in range(W):
            if C[i,W+j] == 0:
                continue
            edge = sqrt(C[i+W,i+W]*C[j,j])
            P[i,W+j] = P[W+j,i] = edge
    return P


def partial_transpose(C):
    D = len(C)//2
    return C.reshape(2,D,2,D).transpose(2,1,0,3).reshape(2*D,2*D)


def finite_checks():
    checks = 0
    for t in [Fraction(2,3),Fraction(4,5),Fraction(99,100)]:
        lam = t*t
        for N in range(1,15):
            H = [[hyper(N,p,q,lam) for q in range(N+1)] for p in range(N+1)]
            for p in range(N):
                for q in range(N):
                    # (1-lambda)*lambda/N <= -mixed log difference
                    # <= (1-lambda)/(lambda^2 N); monotonicity is exact.
                    ratio = H[p+1][q]*H[p][q+1]/(H[p][q]*H[p+1][q+1])
                    assert ratio >= 1
                    z = log(float(ratio))
                    assert float((1-lam)*lam/N)-1e-14 <= z <= float((1-lam)/(lam**2*N))+1e-14
                    inc1 = 1-H[p+1][q]/H[p][q]
                    inc2 = 1-H[p+1][q+1]/H[p][q+1]
                    assert lam/N <= (inc2-inc1)/(1-lam) <= 1/(lam*N)
                    checks += 1
        for n,m in product(range(15),repeat=2):
            a = 1/lam
            T = lambda v,w: G(v,w,a)/comb(v+w,v)
            assert T(n,m)*T(n+1,m+1) >= T(n+1,m)*T(n,m+1)
    print(f"Verified {checks} weighted subset increments and 675 rational photon-table minors.")


def check_paths():
    blocks = 0
    for x,y,maxm in [((0,),(1,),9),((2,),(0,),9),((0,1),(1,0),4),
                     ((2,0),(0,1),4),((0,1,1),(1,0,1),3)]:
        for t in [.95,.99,.999]:
            words,C = choi_entries(x,y,maxm,t)
            W = len(words)
            P = clipped(C)
            lam = t*t
            beta = (1-lam)/(lam**2*log(2))
            for mat in [C,P,partial_transpose(P),C-(1-beta)*P,(1+beta)*P-C]:
                assert np.linalg.eigvalsh(mat).min() > -8e-14
            # Actual relative phase ensemble can be evaluated edge by edge.
            for i,w in enumerate(words):
                for j,v in enumerate(words):
                    if C[i,W+j] == 0:
                        continue
                    logR, S, logH, q_model = 0.,0.,0.,1.
                    for xa,ya,wb,vb in zip(x,y,w,v):
                        s = abs(xa-ya)
                        if s == 0:
                            q_model *= float(diagonal(xa,wb,t))
                            continue
                        n,m = min(xa,ya),min(wb,vb)
                        N = n+m+s
                        S += s*s/N
                        logR += log(factorial(N))-0.5*(log(factorial(N-s))+log(factorial(N+s)))
                        hmatrix = lambda a,b: hyper(N,a,b,lam)
                        logH += log(hmatrix(xa,ya))-.5*(log(hmatrix(xa,xa))+log(hmatrix(ya,ya)))
                        q_model *= cross(n,m,s,t)
                    h = sqrt(C[i+W,i+W]*C[j,j]/(C[i,i]*C[W+j,W+j]))
                    assert log(h) <= logR+1e-12
                    actual = log(C[i,W+j]/P[i,W+j])
                    assert abs(actual-logH)<1e-12 and abs(C[i,W+j]-q_model/2)<1e-13
                    assert lam*(1-lam)/2*S-1e-12 <= actual <= (1-lam)/(2*lam**2)*S+1e-12
                    blocks += 1
    print(f"Compared {blocks} independent Kraus coherences and all 15 clipped Choi matrices.")


def four_word_example(t):
    # Two words 1100 and 0011, both containing two photons.
    a = (1+t*t)**2
    b = t**4
    return (1-b)/(a+b), (a+b)/(1+t)**8


def ppt_batch_bound(t):
    beta = (1-t*t)/(t**4*log(2))
    if beta >= 1: return beta, None
    bits = ((1+beta)*log1p(beta)+(1-beta)*log1p(-beta))/(2*log(2))
    return beta, bits


def local_noise(n,j,t):
    """Diagonal residual and the extra weight needed for a PPT comparison."""
    g = 1+t
    def coherence_squared(v):
        a = sum(comb(n,i)*comb(v,i)*t**(n+v-2*i)/Fraction(i+1)
                for i in range(min(n,v)+1))
        return (n+1)*(v+1)*a*a/g**(2*(n+v+2))
    P = diagonal(n,j,t)
    Q = diagonal(n+1,j,t)
    already = coherence_squared(j-1)/diagonal(n,j-1,t) if j else 0
    correction = coherence_squared(j)/diagonal(n,j+1,t) - Q
    return P,Q,Q-already,correction


def local_channels(n,t,levels):
    """Arrays indexed by input i,j and by two individual output occupations."""
    N = np.zeros((2,2,levels,levels))
    M = np.zeros_like(N)
    for j in range(levels):
        p,q,res,cor = map(float,local_noise(n,j,t))
        N[0,0,j,j]=M[0,0,j,j]=p
        N[1,1,j,j]=q
        M[1,1,j,j]=q+cor
        if j+1 < levels:
            e = cross(n,j,1,float(t))
            N[1,0,j+1,j]=M[1,0,j+1,j]=e
            N[0,1,j,j+1]=M[0,1,j,j+1]=e
    return N,M


def encoded_matrix(sites, labels):
    dimension = prod(site.shape[-1] for site in sites)
    result = np.zeros((len(labels)*dimension,)*2)
    for i,x in enumerate(labels):
        for j,y in enumerate(labels):
            cell = np.array([[1.]])
            for a,b,site in zip(x,y,sites):
                cell = np.kron(cell,site[a,b])
            result[i*dimension:(i+1)*dimension,j*dimension:(j+1)*dimension] = cell
    return result/len(labels)


def sparse_checks():
    equations = 0
    for t in [Fraction(9,10),Fraction(19,20),Fraction(99,100)]:
        xi = (1-t*t)/t**4
        eps = xi/(1-xi)
        for n,j in product(range(12),range(14)):
            p,q,res,cor = local_noise(n,j,t)
            assert 0 <= cor <= eps*res and 0 <= res <= q
            assert cor <= xi*q/(n+j+1)
            equations += 1
        for baseline,h,levels in [((0,1,2),1,3),((1,0,2),2,2),((1,4),2,3)]:
            local = [local_channels(n,t,levels) for n in baseline]
            labels = [v for v in product((0,1),repeat=len(local)) if sum(v)<=h]
            N = encoded_matrix([p[0] for p in local], labels)
            M = encoded_matrix([p[1] for p in local], labels)
            k,D = len(labels),levels**len(local)
            Mp = M.reshape(k,D,k,D).transpose(2,1,0,3).reshape(k*D,k*D)
            for mat in [N,M,Mp,M-N,(1+float(eps))**h*N-M]:
                assert np.linalg.eigvalsh(mat).min() > -2e-13
    print(f"Verified {equations} rational local CP comparisons and 9 full many-word optical codes.")


def bias_data(n,t,cutoff=170):
    # Relative PPT cost for one active photon. Summation limits here are
    # only for the table. The analytical bound in the theorem includes all counts.
    xi = (1-t*t)/t**4
    eps = xi/(1-xi)
    gam = fsum(float(local_noise(n,j,t)[3]) for j in range(cutoff))
    p = gam/float(eps)
    ell = log1p(float(eps))
    return p,(log1p(float(eps)*p)-p*ell)/log(2)


def one_mode_raw(delta, last=26):
    t = 1-delta
    power = 118337/32768
    total = 0.
    for j in range(0,last+1,2):
        P,Q = diagonal(0,j,t),diagonal(1,j,t)
        P1,Q1 = diagonal(0,j+1,t),diagonal(1,j+1,t)
        eta = P1/Q
        p = (P+P1+eta*(Q+Q1))/2
        w = P1*((((j+1)/(j+t*t))**.5)-1)/p
        total += p*(w/delta)**power
    return total


def compare_costs():
    t = Fraction(99,100)
    xi = (1-t*t)/t**4
    ell = -log1p(-float(xi))
    print("At t=.99: active photons for 90% >=", int(np.ceil(log(9)/ell)),
          "; bound per active photon in bits",ell*ell/(8*log(2)))
    for n in (0,1,2,5):
        p,cost = bias_data(n,t)
        print(f"base {n}: preferred flag probability {p:.7f}; bound {cost:.9g} ebits")
    power = 118337/32768
    even = fsum(2**(-j-1)*(1+(j+2)/(8*(j+1)))*(4/(9*j+10))**power
                for j in range(0,100,2))
    two_mode = 3/32*(2/3)**power
    print(f"single-mode even flags: {even:.10f}; single two-mode count: "
          f"{two_mode:.10f}; ratio {even/two_mode:.8f}")
    assert abs(one_mode_raw(1e-6)-even)<1e-6


def check_constructive_rate():
    power = 118337/32768
    strength = 0.0
    bench = 3/32 * (2/3)**power
    constants = []
    for m,X in [(0,Fraction(9,8)), (1,Fraction(3,4))]:
        t = Fraction(1)
        A = diagonal(0,m,t)
        B = diagonal(0,m+2,t)
        C = diagonal(2,m,t)
        D = diagonal(2,m+2,t)
        # Initial excited-to-ground odds are 9/8. The Alice and Bob
        # filters give equal crossed weights at the physical noise level.
        Y = X*C/B
        a = Fraction(8,17)/Y
        p = a*(A+2*X*C+X*Y*D)
        g = 2*a*X*C*Fraction(4,m+2)/p
        constants.append((p,g))
        strength += float(p)*float(g)**power
        for delta in [1e-5,1e-7]:
            t = 1-delta
            Af,Bf,Cf,Df = diagonal(0,m,t),diagonal(0,m+2,t),diagonal(2,m,t),diagonal(2,m+2,t)
            y = float(X)*Cf/Bf
            scale = (8/17)/y
            prob = scale*(Af+2*float(X)*Cf+float(X)*y*Df)
            e = cross(0,m,2,t)
            adv = 2*scale*(sqrt(float(X)*y)*e-float(X)*Cf)/prob
            assert abs(adv/delta-float(g)) < 4*delta
    assert constants==[(Fraction(1043,2448),Fraction(576,1043)),
                       (Fraction(407,2448),Fraction(192,407))]
    assert 2.81 < strength/bench < 2.82
    nontrivial = 2*log(1.5)
    a = log(2)
    z = 0.4*nontrivial
    assert exp(-1+1.5*(nontrivial-a)) < z*exp(z)
    for p in [.05,.2,.5,.95]:
        for h in [1,4,15]:
            eps = .1
            tilt = (1+eps)*p/(1+eps*p)
            for j in range(h+1):
                v = comb(h,j)*p**j*(1-p)**(h-j)
                v1 = comb(h,j)*tilt**j*(1-tilt)**(h-j)
                assert abs(v*(1+eps)**j/(1+eps*p)**h-v1)<5e-15
    print("Two accepted flags: %.10f times the weak-pair coefficient; "
          "%.7f times the two-mode single-count coefficient." % (strength,strength/bench))


def main():
    finite_checks()
    check_paths()
    sparse_checks()
    compare_costs()
    check_constructive_rate()
    for t in [.95,.99,.999,.9999]:
        delta = 1-t
        w,p = four_word_example(t)
        beta,bits = ppt_batch_bound(t)
        print(f"t={t:.4f}, four-mode Bell excess/delta={w/delta:.8f}, "
              f"p={p:.8g}, beta={beta:.7f}, ebits per two-word batch <= {bits:.8g}")
    for t in [Fraction(99,100),Fraction(999,1000)]:
        w,p = four_word_example(t)
        assert w>0 and p>0
    assert abs(four_word_example(1-1e-7)[0]/1e-7-.8)<1e-6


if __name__ == "__main__":
    main()
