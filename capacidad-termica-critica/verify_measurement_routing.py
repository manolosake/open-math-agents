"""Finite checks for effective Pauli measurements, routing and a two-stage noise law.

Run with Python 3.10 or newer and NumPy. Binary symplectic labels have the
X coordinates in their low n bits and the Z coordinates in their high n bits.
"""
from fractions import Fraction
from itertools import product
from math import erf, exp, lgamma, log, log2, pi, sqrt
import numpy as np


def bracket(n, a, b):
    mask = (1 << n)-1
    return (((a & mask) & (b >> n)) ^ ((b & mask) & (a >> n))).bit_count() % 2


def span(items):
    space = {0}
    for a in items:
        space |= {b ^ a for b in space}
    return frozenset(space)


def basis(space):
    axes, current = [], {0}
    for h in sorted(space):
        if h not in current:
            axes.append(h)
            current |= {x ^ h for x in current}
    return axes


def isotropic_spaces(n):
    layers = [{frozenset({0})}]
    for _ in range(n):
        next_layer = set()
        for old in layers[-1]:
            for v in range(1,4**n):
                if v not in old and all(not bracket(n,u,v) for u in old):
                    next_layer.add(frozenset(old | {u ^ v for u in old}))
        layers.append(next_layer)
    return layers


def pauli(n, word):
    d = 2**n
    indices = np.arange(d)
    x,z = word % d, word >> n
    phase = (1j)**(x & z).bit_count()
    out = np.zeros((d,d), complex)
    out[indices ^ x,indices] = [phase*(-1)**((int(v) & z).bit_count()) for v in indices]
    return out


def projector(n, axes, signs):
    ident = np.eye(2**n, dtype=complex)
    p = ident
    for h,y in zip(axes,signs):
        p = p @ ((ident + (1-2*y)*pauli(n,h))/2)
    return p


def readout_checks(spaces):
    rng = np.random.default_rng(20261202)
    count = reversible = 0
    for n,layers in spaces.items():
        for m,layer in enumerate(layers):
            codes = sorted(layer,key=lambda s:tuple(sorted(s)))
            for ix in rng.choice(len(codes),size=min(len(codes),9),replace=False):
                old = codes[int(ix)]
                s = basis(old)
                alpha = rng.integers(0,2,len(s))
                ps = projector(n,s,alpha)
                for t in range(n+1):
                    tests = [1 << (n+i) for i in range(t)]
                    total = span(tests)
                    commuting = frozenset(v for v in total if all(not bracket(n,v,h) for h in s))
                    keep = basis(commuting)
                    q = t-len(keep)
                    for bits in product((0,1),repeat=t):
                        bitword = sum(b << i for i,b in enumerate(bits))
                        effective = ps @ projector(n,keep,[((v >> n) & bitword).bit_count()%2 for v in keep])
                        pt = projector(n,tests,bits)
                        K = pt @ ps
                        np.testing.assert_allclose(K.conj().T @ K, effective/2**q, atol=1e-12)
                        # The reversal works on coherences with an arbitrary reference.
                        recovered = 2**q * K.conj().T @ (K @ effective)
                        np.testing.assert_allclose(recovered,effective,atol=2e-12)
                        count+=1
                        reversible+=int(q==t and np.trace(effective).real>0)
    print(f"{count} exact-projector identities agree numerically, including {reversible} reversible outcomes.")


def families_and_orbits(spaces):
    observed_pairs = tests = rank_trials = 0
    for n,layers in spaces.items():
        V = set(range(4**n))
        for m,layer in enumerate(layers):
            for s in layer:
                p = sum(v not in s and all(not bracket(n,u,v) for u in s) for v in V-{0})
                assert p == 2**(2*n-m)-2**m
                rank_trials += 1
            for t in range(max(1,m),n+1):
                T = span(1 << (n+j) for j in range(t))
                ortho = {v for v in V if all(not bracket(n,u,v) for u in T)}
                counts = dict.fromkeys(V-{0},0)
                total = 0
                for s in layer:
                    zero = frozenset(v for v in T if all(not bracket(n,u,v) for u in s))
                    if len(zero) != 2**(t-m):
                        continue
                    effective = {u ^ v for u in s for v in zero}
                    assert len(effective)==2**t
                    total+=1
                    for v in effective-{0}: counts[v]+=1
                assert total
                target_t = Fraction(2**(t-m)-1,2**t-1)
                target_o = Fraction(2**t-2**(t-m),4**n-2**(2*n-t))
                for v,num in counts.items():
                    desired = target_t if v in T else (0 if v in ortho else target_o)
                    assert Fraction(num,total)==desired
                    observed_pairs += 1
                tests+=1
    print(f"{rank_trials} isotropic spaces reproduce the rank transition exactly.")
    print(f"{tests} ensembles and {observed_pairs} labelled differences reproduce all three collision probabilities.")


def prescribed_sites(spaces):
    checked=good=0
    for n,layers in spaces.items():
        for m,layer in enumerate(layers):
            for s in layer:
                axes=basis(s)
                columns=[[sum(bracket(n,local,h) << k for k,h in enumerate(axes))
                          for local in (1<<site,1<<(site+n))] for site in range(m)]
                possible=any(len(span(choices))==2**m for choices in product(*columns))
                hall=all(len(span(c for i, pair in enumerate(columns) if mask >> i & 1 for c in pair))>=2**mask.bit_count()
                         for mask in range(2**m))
                assert hall==possible
                checked+=1;good+=int(possible)
    print(f"Independent single-site axes exist in {good} of {checked} small routing tests; every transversal criterion agrees.")


def critical_numeric(n,a,u,z):
    t=int(a*n); k=n-t
    b=log2(3)/2; c=2/3
    var=(1-a)*b*b+a*c*c/2; cov=(1-a)*b+a*c/2
    J=1-a/2; d=z*sqrt(var)
    def normal(x): return (1+erf(x/sqrt(2)))/2
    def phi(x): return exp(-x*x/2)/sqrt(2*pi)
    zu=z-u*cov/sqrt(var)
    gaussian=normal(zu)*log(normal(zu)/normal(z)) + .5*u*u*J*(1-normal(zu)) + u*cov/sqrt(var)*phi(zu)
    def pmf(k,p):
        return np.array([exp(lgamma(k+1)-lgamma(j+1)-lgamma(k-j+1)+j*log(p)+(k-j)*log(1-p)) for j in range(k+1)])
    D=np.arange(t+1)[:,None]; I=np.arange(k+1)[None,:]
    heavy=b*(2*I-k)+c*(t/2-1.5*D)>=d*sqrt(n)
    x=u/sqrt(n)
    p0=pmf(t,1/3)[:,None]*pmf(k,.5)
    pu=pmf(t,(1-x)/3)[:,None]*pmf(k,(1+x)/2)
    ll=(t-D)*np.log1p(x/2)+D*np.log1p(-x)+I*np.log1p(x)+(k-I)*np.log1p(-x)
    low0=np.sum(p0[~heavy]);lowu=np.sum(pu[~heavy])
    actual=lowu*log(lowu/low0)+np.sum((pu*ll)[heavy])
    assert abs(gaussian-actual)<.0035
    return gaussian,actual


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    spaces={n:isotropic_spaces(n) for n in (1,2,3)}
    readout_checks(spaces)
    families_and_orbits(spaces)
    prescribed_sites(spaces)
    for z in (-1,0,1):
        limit,finite=critical_numeric(2048,.5,1,z)
        print(f"Two-stage divergence at standardized cutoff {z}: limit {limit:.8f}, binomial {finite:.8f} nats.")
