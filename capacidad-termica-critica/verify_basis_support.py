"""Finite checks for Basis changes in weak Bell-pair distillation.

Run with Python 3.10 or later and NumPy. All code enumerators use Fractions.
The numerical tests check matrix constructions and finite examples. The
asymptotic bounds are proved in the accompanying manuscript.
"""
from fractions import Fraction
from math import ceil, exp, log, log1p, log2, sqrt

import numpy as np


def all_linear_codes(n):
    spaces = {frozenset([0])}
    for word in range(1, 1 << n):
        extensions = {space | {v ^ word for v in space}
                      for space in spaces if word not in space}
        spaces.update(extensions)
    return sorted(tuple(sorted(space)) for space in spaces)


def syndrome_tests():
    x = Fraction(1, 23)
    r, h = (1-x)/(2+x), (1+2*x)/(2+x)
    eta = (1-h)/(1-r)
    count = 0
    for n in range(1, 6):
        errors = range(1 << n)
        for space in all_linear_codes(n):
            q = len(space).bit_length()-1
            signatures = {tuple((a&e).bit_count() % 2 for a in space)
                          for e in errors}
            assert len(signatures) == len(space)
            eig = {}
            for t in (r, h):
                weights = [t**i for i in range(n+1)]
                noise = [(1-t)**i*(1+t)**(n-i)/2**n for i in range(n+1)]
                actual = {signs: Fraction(0) for signs in signatures}
                for e in errors:
                    signs = tuple((a&e).bit_count() % 2 for a in space)
                    actual[signs] += noise[e.bit_count()]
                for signs in signatures:
                    value = sum((-1)**s*weights[a.bit_count()]
                                for a,s in zip(space,signs))
                    assert value == len(space)*actual[signs]
                eig[t] = actual
            for signs in signatures:
                assert eta**q*eig[r][signs] <= eig[h][signs] <= (2-eta)**q*eig[r][signs]
                count += 1
    print(f"{count} rational syndrome comparisons, including every binary code through five sites.")


def x_state(diagonal, even, odd):
    rho = np.diag(np.array(diagonal, dtype=complex))
    rho[0,3], rho[3,0] = even, np.conj(even)
    rho[1,2], rho[2,1] = odd, np.conj(odd)
    return rho


def isotropic(x):
    s, p, c = (2+x)/3, (1-x)/3, (1+2*x)/3
    return x_state([s/2,p/2,p/2,s/2], c/2, 0)


def product_state(sites):
    rho = np.ones((1,1), dtype=complex)
    for site in sites:
        rho = np.kron(rho,site)
    n = len(sites)
    axes = [2*j for j in range(n)] + [2*j+1 for j in range(n)]
    axes += [2*n+i for i in axes]
    return rho.reshape([2]*(4*n)).transpose(axes).reshape(4**n,4**n)


def lowest(matrix):
    return np.linalg.eigvalsh(matrix)[0]


def normalize(matrix):
    return matrix/matrix.trace().real


def entropy(rho):
    eig = np.linalg.eigvalsh(rho)
    assert eig[0] > -2e-12
    pos = eig[eig > 1e-15]
    return -np.dot(pos,np.log2(pos))


def matrix_log(state):
    values, vectors = np.linalg.eigh(state)
    assert min(values) > 0
    return (vectors*np.log2(values))@vectors.conj().T


def direct_comparisons():
    rng = np.random.default_rng(20261202)
    tests = 0
    phi = np.array([1,0,0,1])/sqrt(2)
    for n in (2,3,4):
        size = 2**n
        for x in (.007,.04,.22):
            s,p = (2+x)/3,(1-x)/3
            eta = (1-x)/(1+2*x)
            phys = product_state([isotropic(x)]*n)
            comp = product_state([x_state([s/2,p/2,p/2,s/2],p/2,0)]*n)
            for _ in range(9):
                span = [0]
                for word in rng.choice(np.arange(1,size),size=rng.integers(1,n+1),
                                       replace=False):
                    if word not in span:
                        span += [a^int(word) for a in span]
                shift = int(rng.integers(size))
                support = [a^shift for a in span]
                q = len(span).bit_length()-1
                indices = [a*size+b for a in support for b in range(size)]
                block, reference = (m[np.ix_(indices,indices)] for m in (phys,comp))
                assert lowest(block-eta**q*reference) > -2e-12
                assert lowest((2-eta)**q*reference-block) > -2e-12
                A = rng.normal(size=(2,len(span))) + 1j*rng.normal(size=(2,len(span)))
                B = rng.normal(size=(2,size)) + 1j*rng.normal(size=(2,size))
                filt = np.kron(A,B)
                output = normalize(filt@block@filt.conj().T)
                fid = (phi@output@phi).real
                assert fid/(1-fid) <= ((1+5*x)/(1-x))**q + 2e-12
                tests += 1
    print(f"{tests} projected physical matrices compared with separable matrices and unequal filters.")


def rectangle_tests():
    rng = np.random.default_rng(56073)
    tested = 0
    for n in (1,2,3,4):
        size = 2**n
        for _ in range(6):
            local = []
            for i in range(n):
                diag = rng.dirichlet([2]*4)
                L,M = sqrt(diag[0]*diag[3]),sqrt(diag[1]*diag[2])
                u = min(L,sqrt(L*M))*rng.uniform(.05,.995)*np.exp(2j*np.pi*rng.random())
                v = min(M,sqrt(L*M))*rng.uniform(.05,.995)*np.exp(2j*np.pi*rng.random())
                local.append(x_state(diag,u,v))
            rho = product_state(local)
            a = rng.permutation(size)[:rng.integers(1,size+1)]
            b = rng.permutation(size)[:rng.integers(1,size+1)]
            idx = [int(i)*size+int(j) for i in a for j in b]
            weights = np.kron(rng.uniform(.1,2,len(a)),rng.uniform(.1,2,len(b)))
            out = normalize(rho[np.ix_(idx,idx)]*np.outer(weights,weights))
            marginal = np.trace(out.reshape(len(a),len(b),len(a),len(b)),axis1=0,axis2=2)
            assert np.allclose(marginal,np.diag(marginal.diagonal()))
            scale = np.tile(marginal.diagonal().real**(-.25),len(a))
            collision = np.vdot(out*np.outer(scale,scale),out*np.outer(scale,scale)).real
            assert collision <= 1+1e-12 and entropy(marginal)-entropy(out) <= 1e-11
            # The charging inequality also holds for a noncommuting physical perturbation.
            vec = rng.normal(size=len(idx))+1j*rng.normal(size=len(idx))
            vec /= np.linalg.norm(vec)
            pert = .71*out+.29*np.outer(vec,vec.conj())
            pb = np.trace(pert.reshape(len(a),len(b),len(a),len(b)),axis1=0,axis2=2)
            rel = np.trace(pert@(matrix_log(pert)-matrix_log(out))).real
            assert entropy(pb)-entropy(pert) <= 2*rel+2e-11
            tested += 1
    print(f"{tested} weighted nonlinear X-state filters, collision traces and entropy comparisons.")


def repetition_tests():
    for x in (.003,.01,.04,.13,.21):
        r,h = (1-x)/(2+x), (1+2*x)/(2+x)
        for n in range(1,5):
            D = 2**n
            matched = [0,D-1]
            idx = [a*D+b for a in matched for b in matched]
            projected = normalize(product_state([isotropic(x)]*n)[np.ix_(idx,idx)])
            d,v = r**n/(1+r**n), h**n/(1+r**n)
            assert np.allclose(projected,x_state([(1-d)/2,d/2,d/2,(1-d)/2],v/2,0))
            if n>1:
                off = [1,D-2]
                bad = [a*D+b for a in matched for b in off]
                rejected = product_state([isotropic(x)]*n)[np.ix_(bad,bad)]
                assert np.allclose(rejected,np.diag(rejected.diagonal()))
    for x in (1e-5,.0001,.001,.01):
        r,h = (1-x)/(2+x), (1+2*x)/(2+x)
        g2 = (6*x+3*x*x)/(5+2*x+2*x*x)
        k = int(1/g2); d0 = (k-1)/(k*(k+1)); d1 = (k-1)/(2*(k+1))
        for t in range(1,220):
            d,v = r**t/(1+r**t), h**t/(1+r**t)
            assert v-d <= g2+2e-15
            if d >= d0:
                assert d<=d1 and v-d<=1/k+2e-15
            else:
                assert v*v/d <= 4*(k-1-k*d)/(k-1)**2
    print("20 matched repetition matrices and 876 component extension inequalities.")


def dephasing_cost(n, checks, hubs, x):
    """Trace norm summed over every physical syndrome and bit-error sector."""
    groups = {}
    for word in range(1 << n):
        signs = tuple((word & check).bit_count() % 2 for check in checks)
        groups.setdefault(signs, []).append(word)
    local = isotropic(x)
    hub_mask = sum(1 << site for site in hubs)
    norm, trace = 0.0, 0.0
    for words in groups.values():
        words = np.asarray(words)
        pivot_value = words & hub_mask
        differs = pivot_value[:, None] != pivot_value[None, :]
        for error in range(1 << n):
            # Bob's record follows from Alice's record and the error pattern.
            matrix = np.ones((len(words), len(words)), complex)
            for i in range(n):
                a = (words >> i) & 1
                b = a ^ ((error >> i) & 1)
                row = 2*a + b
                matrix *= local[row[:, None], row[None, :]]
            norm += np.abs(np.linalg.eigvalsh(matrix*differs)).sum()
            trace += matrix.trace().real
    assert abs(trace-1) < 2e-12
    return norm


def overlapping_star_tests():
    for x in (0.0, .01, .15, .7):
        p, c = (1-x)/3, (1+2*x)/3
        kappa = c*(1+p)
        for m in (1, 2, 3):
            checks = [1 | (3 << (2*i+1)) for i in range(m)]
            norm = dephasing_cost(1+2*m, checks, [0], x)
            assert abs(norm-c*kappa**m) < 3e-12
        # These two stars share physical checks and leaf sites.
        triples = [(0,1,2), (0,3,4), (1,3,5), (1,2,4)]
        masks = [sum(1 << i for i in triple) for triple in triples]
        norm = dephasing_cost(6, masks, [0,1], x)
        assert norm <= 2*c*kappa**2 + 2e-12
    print("12 full-record star dephasing identities and 4 overlapping two-hub bounds.")


def excitation_marginals():
    phase = np.exp(2j*np.pi/3)
    flip = np.array([[0,1],[1,0]],complex)
    ident = np.eye(2,dtype=complex)
    hadamard = np.array([[1,1],[1,-1]],complex)/sqrt(2)
    def axial(rho):
        out = np.zeros_like(rho, dtype=complex)
        for j in range(3):
            rotation = np.diag([1,phase**j])
            for b in (ident,flip):
                u=b@rotation
                gate=np.kron(u.conj(),u)
                out += gate@rho@gate.conj().T/6
        return out
    for k in range(2,7):
        for z in (.025,1/(k+1),.6):
            vec = np.zeros(2**(k+1))
            vec[0]=sqrt(1-z)
            for site in range(k):
                vec[2**k+(1<<site)]=sqrt(z/k)
            bip=vec.reshape(4,-1)
            raw=bip@bip.T
            d=z*(k-1)/k
            v=2*sqrt(z*(1-z)/k)
            expected=x_state([(1-d)/2,d/2,d/2,(1-d)/2],v/2,0)
            assert np.allclose(axial(raw),expected)
            gate=np.kron(hadamard,hadamard)
            rotated=axial(gate@expected@gate.T)
            new_d=(1-v)/2
            assert abs(rotated[1,1].real-new_d/2)<1e-13
            assert abs(2*rotated[0,3].real-new_d-(v-d))<1e-13
    print("15 explicit symmetric single-excitation marginals and their equatorial rotations.")



def broadcast_test(n, words, weights, x, k):
    N,m = 2**n,len(words)
    s,p = (2+x)/3,(1-x)/3
    r,h = p/s,(1+2*x)/(2+x)
    D = np.array([[(a^b).bit_count() for b in words] for a in range(N)])
    raw = s**(n-D)*p**D * np.asarray(weights)
    P = raw.sum(axis=1)/raw.sum()
    Q = raw/raw.sum(axis=1,keepdims=True)
    overlaps = np.sqrt(Q)@np.sqrt(Q).T
    J = max(sum(((h/sqrt(r))**(a^b).bit_count()+(h*sqrt(r))**(a^b).bit_count())/2
                for b in words if b != a) for a in words)
    assert k*J<1
    phys = np.zeros((N*m,N*m))
    parent = np.zeros((N*m**k,N*m**k))
    pos = {b:i for i,b in enumerate(words)}
    for e in range(N):
        subset = [b^e for b in words]
        gram = np.eye(m)
        for i,a in enumerate(subset):
            for j,b in enumerate(subset):
                if i!=j and not ((a^b)&e):
                    gram[i,j]=k*h**(a^b).bit_count()/overlaps[a,b]
                ca,cb = pos[a^e],pos[b^e]
                if not ((a^b)&e):
                    phys[a*m+ca,b*m+cb] = (sqrt(P[a]*Q[a,ca]*P[b]*Q[b,cb])
                                           *h**(a^b).bit_count())
        assert lowest(gram)>-2e-12
        for passive in range(m):
            amps=np.array([sqrt(P[a]*Q[a,pos[a^e]]*Q[a,passive]) for a in subset])
            mat=gram*np.outer(amps,amps)/k
            for active in range(k):
                labels=[]
                for a in subset:
                    receivers=[passive]*k
                    receivers[active]=pos[a^e]
                    labels.append(np.ravel_multi_index((a,*receivers),(N,)+(m,)*k))
                parent[np.ix_(labels,labels)]+=mat
    assert abs(np.trace(parent)-1)<2e-13 and lowest(parent)>-2e-12
    for active in range(k):
        order=[0,active+1]+[j+1 for j in range(k) if j!=active]
        axes=order+[k+1+i for i in order]
        grouped=parent.reshape(((N,)+(m,)*k)*2).transpose(axes)
        grouped=grouped.reshape(N*m,m**(k-1),N*m,m**(k-1))
        assert np.allclose(np.trace(grouped,axis1=1,axis2=3),phys,atol=1e-13)
    return k*J


def routine_budget():
    checks = 0
    for x in (.001,.01,.05,.15,.4):
        r,h=(1-x)/(2+x),(1+2*x)/(2+x)
        for t in (1,2,3,5,12,20,55):
            d=r**t/(1+r**t)
            v=h**t/(1+r**t)
            for m in (1,2,5,18,150,1200):
                logh=log1p(-2*d/(1+v))
                logr=log1p(-v)-log1p(v)
                # Factoring out the larger power avoids cancellation near zero.
                out=exp(m*logh)*(-np.expm1(m*(logr-logh)))/(1+exp(m*logr))
                assert out <= (v-d)/d+1e-12
                assert out <= 2*m*(v-d)+1e-12
                assert out <= 400*x*log(2*m)+1e-12
                checks+=1
    print(f"{checks} finite transverse groups satisfy both input-budget inequalities.")



def rates():
    a0=log(2)/3
    gamma=2*log(2)*a0
    for x in (.05,.01,.002,.0001):
        r,h=(1-x)/(2+x),(1+2*x)/(2+x)
        first=ceil(log(2)/log(h/r))
        for t in range(1,first+1):
            d=r**t/(1+r**t)
            lam=exp(t*log(h/r))
            if lam-2+d*((lam-1)**2+1)>0:
                break
        assert abs(t*x-a0)<3*x
        print(f"x={x:g}: earliest transverse violation at t={t}, xt={x*t:.7f}.")
    a=.38
    for x in (.01,.002,.001):
        t=ceil(a/x)
        r=(1-x)/(2+x)
        d=r**t/(1+r**t)
        v=d*exp(t*(log1p(2*x)-log1p(-x)))
        m=2**ceil(log2(4/d))
        log_good=m*log1p(-2*d/(1+v))
        log_odds=m*(log1p(-v)-log1p(v))
        err=exp(log_odds)/(1+exp(log_odds))
        hb=(-err*log(err)-(1-err)*log1p(-err))/log(2)
        ci=(1-err)*exp(2*log_good)/(2*log(2))-hb
        assert ci>0
        neg_log=-x*(log(ci)+log(v)-log(m)-log(6*t))
        print(f"x={x:g}, a=0.38: certified finite-rate expression -x ln(yield)={neg_log:.8f}.")
    x=.01; f=.9
    print(f"Sharp one-change exponent {gamma:.9f}. At x=.01, 90% requires at least "
          f"{ceil(log(f/(1-f))/(log1p(5*x)-log1p(-x)))} affine coordinates; "
          f"{ceil(log(13)/log1p(x))} inputs suffice with rare success.")


def main():
    syndrome_tests()
    direct_comparisons()
    rectangle_tests()
    repetition_tests()
    excitation_marginals()
    overlapping_star_tests()
    routine_budget()
    for args in [(3,[0,7],[1,.6],.02,3),(6,[0,15,51],[1,.7,.4],.01,2)]:
        value=broadcast_test(*args)
        print(f"Positive {args[-1]}-receiver parent, {len(args[1])} Bob words, kJ={value:.8f}.")
    rates()


if __name__ == "__main__":
    main()
