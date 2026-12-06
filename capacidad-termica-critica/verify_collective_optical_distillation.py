"""Check optical group decoding independently in occupation and qubit bases."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, log, log1p, log2, sqrt

import numpy as np


def close(a, b, tol=3e-11):
    np.testing.assert_allclose(a, b, atol=tol, rtol=tol)


@lru_cache(None)
def words(modes, photons):
    if modes == 0:
        return ((),) if photons == 0 else ()
    return tuple((k,) + tail for k in range(photons, -1, -1)
                 for tail in words(modes-1, photons-k))


def dspace(k, b):
    if k == 0:
        return int(b == 0)
    return comb(k+b-1, b)


@lru_cache(None)
def photon_contraction(k, b):
    """Map Alice and one Bob photon to vacuum and retain the other b-1 photons."""
    full, residual = words(k, b), words(k, b-1)
    shrink = np.zeros((len(residual), k*len(full)))
    index = {w: j for j, w in enumerate(residual)}
    for i, w in product(range(k), full):
        if w[i]:
            lower = list(w)
            lower[i] -= 1
            shrink[index[tuple(lower)], i*len(full)+full.index(w)] = sqrt(w[i])
    close(shrink @ shrink.T, (k+b-1)*np.eye(len(residual)))
    return shrink.T @ shrink


def state(k, b, signal):
    """signal = v/(1+v). This formula includes the spectral endpoint signal=1."""
    c = photon_contraction(k, b)
    density = (1-float(signal))*np.eye(len(c)) + c
    return density/density.trace()


def binary_entropy(p):
    return -sum(v*log2(v) for v in (p, 1-p) if v > 0)


def coordinates(k, b, signal):
    R = Q(k+b-1, b)
    e = (k-1)*signal/(k*(1-signal)+b)
    return R, 1+e, (1+e)/R


def schrodinger_projection(k, b, size, j, signal, density):
    """Physically compress the matrix onto the first group and a fixed photon count."""
    full = words(k, b)
    index = {word: i for i, word in enumerate(full)}
    spectator_count = dspace(k-size, b-j)
    rows = [i*len(full)+index[a+s]
            for i in range(size) for a in words(size, j) for s in words(k-size, b-j)]
    block = density[np.ix_(rows, rows)]
    mass = block.trace()
    if mass == 0:
        close(block, np.zeros_like(block))
        return 0.
    if j:
        expected = np.kron(state(size, j, signal), np.eye(spectator_count)/spectator_count)
        close(block/mass, expected)
    else:
        close(block/mass, np.eye(len(rows))/len(rows))
    return mass*(k//size)


def joint_count(k, b, size, j, signal):
    if b-j < 0:
        return Q(0)
    return (k//size)*Q(dspace(size, j)*dspace(k-size, b-j), dspace(k, b)) * (
        size*(1-signal)+j)/(k*(1-signal)+b)


def positive_count_filter(j, signal):
    """The actual Alice and Bob contractions for one ensemble element of the covariant filter."""
    s = float(signal)
    alice = np.diag([1/sqrt(j), 1.])
    bob = np.zeros((2, j+1))
    bob[0, 0] = bob[1, 1] = sqrt((j+1)/2)
    filt = np.kron(alice, bob)
    output = filt @ state(2, j, s) @ filt.T
    prob = output.trace()
    phi = np.array([1, 0, 0, 1])/sqrt(2)
    x = 2*(phi @ output @ phi)/prob-1
    numerator = (5*j+1)*(1-s)+(3*j-1)*s
    close(prob, numerator/(2*j*(2*(1-s)+j)))
    close(x, (j+1)*s/numerator)
    return prob, x


def sector_tests():
    matrices = comparisons = 0
    for k, b, signal in product((2, 3, 4, 5, 6), (1, 2, 3), (Q(0), Q(1, 5), Q(3, 4), Q(1))):
        rho = state(k, b, signal)
        R, m, w = coordinates(k, b, signal)
        c = photon_contraction(k, b)
        close(np.sum(c*rho.T)/(k+b-1), float(w))
        close(float(R*w), float(m))
        if k <= 4:
            spectrum = np.linalg.eigvalsh(rho)
            actual_i = log2(dspace(k, b))+sum(v*log2(v) for v in spectrum if v > 1e-13)
            rel = -binary_entropy(float(w))+float(w)*log2(float(R))-(1-float(w))*log2(1-1/float(R))
            close(rel-actual_i, (1-float(w))*log2(k+b))
        matrices += 1
        for size in range(2, min(k, 4)+1):
            for j in range(b+1):
                if not dspace(k-size, b-j):
                    continue
                measured = schrodinger_projection(k, b, size, j, signal, rho)
                close(measured, float(joint_count(k, b, size, j, signal)))
                comparisons += 1
    print(f"{matrices} sector matrices and {comparisons} projected count blocks agree.")
    inequalities = 0
    for k, b, s in product((2, 3, 5, 8, 19, 32), (1, 2, 3, 5, 9, 16, 25), (Q(1, 100), Q(1, 3), Q(5, 6), Q(1))):
        R, m, _ = coordinates(k, b, s)
        total = Q(0)
        for j in range(1, b+1):
            numerator = (5*j+1)*(1-s)+(3*j-1)*s
            p = numerator/(2*j*(2*(1-s)+j))
            x = (j+1)*s/numerator
            assert x >= s/(5-2*s)
            if k == 2 and j == b:
                actual_p, actual_x = positive_count_filter(j, s)
                close([actual_p, actual_x], [float(p), float(x)])
            total += joint_count(k, b, 2, j, s)*p
        assert (m-1)/(3*R*s) <= total <= 1
        assert (m-1)**2/(R-1) <= m*(m-1)*s/R
        inequalities += 1
    print(f"{inequalities} exact rational all-count decoders satisfy probability and rate bounds.")


def symmetric_encoder(k):
    entries = words(k, 2)
    enc = np.zeros((k*k, len(entries)))
    for col, occ in enumerate(entries):
        locations = [i for i, count in enumerate(occ) for _ in range(count)]
        i, j = locations
        if i == j:
            enc[i*k+i, col] = 1
        else:
            enc[i*k+j, col] = enc[j*k+i, col] = 1/sqrt(2)
    return enc


def tensor_power(matrix, n):
    out = np.ones((1, 1))
    for _ in range(n):
        out = np.kron(out, matrix)
    return out


def collective_check():
    examples = 0
    for n, u in product((1, 2, 3), (0., .045, .25, .8)):
        k = 2**n
        s = u/(1+u)
        enc = np.kron(np.eye(2), symmetric_encoder(2))
        one = enc @ state(2, 2, s) @ enc.T
        axes = tuple(3*i+l for l in range(3) for i in range(n))
        perm = axes + tuple(i+3*n for i in axes)
        layers = tensor_power(one, n).reshape((2,)*(6*n)).transpose(perm).reshape(k**3, k**3)
        block_encoder = np.kron(np.eye(k), symmetric_encoder(k))
        compressed = block_encoder.T @ layers @ block_encoder
        close(compressed.trace(), 1)
        c = photon_contraction(k, 2)
        w = np.sum(c*compressed.T)/(k+1)
        close(w, 2*(1+u/(4+2*u))**n/(k+1))
        examples += 1
    print(f"{examples} full three-layer inputs reproduce the global rotation's exact spectral weight.")


def partial_trace_qubits(rho, n, keep):
    result = rho.reshape((2,)*(2*n))
    sites = n
    for i in reversed(range(n)):
        if i not in keep:
            result = result.trace(axis1=i, axis2=i+sites)
            sites -= 1
    return result.reshape(2**sites, 2**sites)


def apply_product_channel(superoperator, din, dout, rho, n):
    pairs = tuple(p for i in range(n) for p in (i, n+i))
    interleaved = rho.reshape((din,)*(2*n)).transpose(pairs).reshape(-1)
    output = tensor_power(superoperator, n) @ interleaved
    split = tuple(2*i for i in range(n)) + tuple(2*i+1 for i in range(n))
    return output.reshape((dout,)*(2*n)).transpose(split).reshape(dout**n, dout**n)


def steering_tests():
    rng = np.random.default_rng(1231)
    trials = 0
    for n, u in product((1, 2, 3), (0., .02, .4, 2.)):
        choi = state(2, 2, u/(1+u)).reshape(2, 3, 2, 3)
        channel = 2*choi.transpose(1, 3, 0, 2).reshape(9, 4)
        reverse = 3*choi.transpose(0, 2, 1, 3).reshape(4, 9)
        s = (1+u)/(3*(2+u))
        a, c = 1/3-2*s*s, 4*s*s
        for coherent in (False, True):
            for dim, mapping, dout in [(2, channel, 3), (3, reverse, 2)]:
                size = dim**n
                x = rng.normal(size=(size, size))+1j*rng.normal(size=(size, size))
                if coherent:
                    x[:] = 0
                    x[0, 0] = 1
                rho = x @ x.conj().T
                rho /= rho.trace()
                out = apply_product_channel(mapping, dim, dout, rho, n)
                close(out.trace(), 1)
                if dim == 2:
                    expansion = 0.
                    for j in range(n+1):
                        for subset in combinations(range(n), j):
                            marginal = partial_trace_qubits(rho, n, subset)
                            expansion += a**(n-j)*c**j*np.sum(abs(marginal)**2)
                    purity = np.sum(abs(out)**2)
                    close(purity, expansion)
                    assert purity <= (a+c)**n+1e-12
                    if coherent:
                        close(purity, (a+c)**n)
                else:
                    largest = np.linalg.eigvalsh(out)[-1]
                    ceiling = ((3+2*u)/(4+2*u))**n
                    assert largest <= ceiling+1e-12
                    if coherent:
                        close(largest, ceiling)
                trials += 1
    print(f"{trials} forward and reverse steering calculations agree, including coherent equality cases.")


def asymptotic_checks():
    for k in (20, 100, 1000, 10000):
        b = k
        v = Q(k+b, 2*(k-1)-b)  # m = 3/2
        G = Q((k-1)*(k-2), (k+b-2)*(k+b-3))
        p = Q(2*(k//2)*b, k+b-1)*G*(3+v)/(k+b+b*v)
        f = (3+2*v)/(2*(3+v))
        print(f"K=b={k}, m=3/2: success {float(p):.8f}, conditional Bell fidelity {float(f):.8f}")
    close([float(p), float(f)], [5/32, .7], .0002)
    for delta, alpha in product((.001, .015, .13, .35, .5), (1.001, 2., 4., 13.5, 80.)):
        logmoment = (1-alpha)*log1p(-delta)-log1p((alpha-1)*delta)
        assert logmoment <= (alpha*alpha-1)*delta*delta/2+1e-13
    for n in (100, 10000, 1000000):
        u = 1/sqrt(n)
        log_m = n*(log1p(.75*u)-log1p(.5*u))
        correction = log_m-sqrt(n)/4
        print(f"n={n}: log(m)-sqrt(n)/4 = {correction:.9f}, limiting correction {-5/32:.9f}")
    assert abs(correction+5/32) < .0002
    # The certified lower bound on the hashing yield below uses G >= 1-(b-1)L/K.
    # Work with the ratio to w log_2(m), which can remain finite for tiny w.
    for power in (10, 20, 40, 80):
        m, k = 2**power, 2**(2*power)
        b = k//(2*m)
        w = Q(b*m, k+b-1)
        size = int(m/log(m))
        v = Q((m-1)*(k+b), k-1-b*(m-1))
        fidelity = float((1+size*(1+v))/(size*(size+1+v)))
        entropy_yield = log2(size)-binary_entropy(fidelity)-(1-fidelity)*log2(size*size-1)
        g_lower = 1-Q((b-1)*size, k)
        p_over_w = Q((k//size)*size, k-1)*g_lower*(
            m-1+(size+1)*Q(k-1-b*(m-1), k+b))/m
        ratio = float(p_over_w)*entropy_yield/log2(m)
        print(f"m=2^{power}, w={float(w):.6f}: hashing lower bound / [w log2 m] >= {ratio:.6f}")
        assert 0 < ratio <= 1


if __name__ == "__main__":
    sector_tests()
    collective_check()
    steering_tests()
    asymptotic_checks()
