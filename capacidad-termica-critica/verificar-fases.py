"""Espectros de código, pilotos físicos con todos los signos y segundos momentos."""
from fractions import Fraction as F
from itertools import product
from math import sqrt
import numpy as np


def bits(v):
    return v.bit_count() % 2


def syndrome(matrix, word):
    return sum(bits(row & word) << i for i, row in enumerate(matrix))


def word(matrix, msg):
    out = 0
    for i, row in enumerate(matrix):
        if msg >> i & 1:
            out ^= row
    return out


def paulis(x):
    # Orden por d+2e: I, X, Z, XZ.
    return [(1 + x) / 2] + [(1 - x) / 6] * 3


def probabilities(n, theta):
    return {(d, e): np.prod([theta[(d >> j & 1) + 2 * (e >> j & 1)]
                              for j in range(n)])
            for d in range(2**n) for e in range(2**n)}


def coded(r, n, x):
    k = len(r)
    ref, rx = 2**k, 2**n
    rho = np.zeros((ref * rx, ref * rx))
    labels = np.zeros((rx, ref))
    code = [word(r, a) for a in range(ref)]
    for (d, e), prob in probabilities(n, paulis(x)).items():
        v = np.zeros(ref * rx)
        for a, w in enumerate(code):
            v[a * rx + (w ^ d)] = (-1)**bits(e & w) / sqrt(ref)
        rho += prob * np.outer(v, v)
        labels[d, syndrome(r, e)] += prob
    assert np.allclose(np.linalg.eigvalsh(rho), np.sort(labels.ravel()), atol=2e-13)
    return rho, labels


def rel_entropy(a, b):
    w, u = np.linalg.eigh(a)
    v, z = np.linalg.eigh(b)
    return np.dot(w, np.log(w) - ((u.T @ z)**2) @ np.log(v))


def spectra():
    cases = 0
    for n, r in ((2, [3]), (3, [5, 3]), (4, [7, 10]), (4, [13, 6, 3])):
        for x in (.001, .025, .10):
            rho, labels = coded(r, n, x)
            # Referencia de borde óptimo como simple control de la comparación.
            sep, labels0 = coded(r, n, 0.)
            expected = np.sum(labels * np.log(labels / labels0))
            assert abs(rel_entropy(rho, sep) - expected) < 1e-12
            cases += 1
    return cases


def bell_sites(d, e, n):
    size = 2**n
    vec = np.zeros(size * size)
    for a in range(size):
        vec[a * size + (a ^ d)] = (-1)**bits(a & e) / sqrt(size)
    return vec


def pilot_checks(n, check, t, x):
    # Convención de eje: los t sitios piloto son los bits altos.
    rest = n - t
    a, b = 2**t, 2**rest
    masks = [word(check, u) for u in range(2**len(check))]
    assert len(set(m >> rest for m in masks)) == len(masks)
    # Impone el código primero en base computacional (independiente de Fourier).
    words = [j for j in range(2**n) if syndrome(check, j) == 0]
    direct = np.zeros((a, b*b, b*b))
    probs = probabilities(n, paulis(x))
    h = np.array([[(-1)**bits(j & w)/sqrt(a) for w in range(a)] for j in range(a)])
    for (d, e), p in probs.items():
        state = np.zeros((a, b, a, b))
        for w in words:
            v = w ^ d
            state[w >> rest, w % b, v >> rest, v % b] = (-1)**bits(w & e)/sqrt(len(words))
        post = np.einsum("ji,ialb,zl->jzab", h, state, h).reshape(a, a, b*b)
        for i, j in product(range(a), repeat=2):
            v = post[i, j]
            direct[i ^ j] += p * np.outer(v, v)
    # La mezcla tras decodificación de pilotos, calculada por otro camino.
    q = (1-x)/3
    small = probabilities(rest, paulis(x))
    predicted = np.zeros_like(direct)
    for mask in masks:
        tail = np.zeros((b*b, b*b))
        for (d, e), p in small.items():
            v = bell_sites(d, e ^ (mask % b), rest)
            tail += p * np.outer(v, v)
        for z in range(a):
            weight = ((mask >> rest) ^ z).bit_count()
            lhood = q**weight * (1-q)**(t-weight)
            predicted[z] += tail * lhood / len(masks)
    assert np.max(abs(predicted-direct)) < 2e-13
    assert abs(np.trace(direct, axis1=1, axis2=2).sum()-1) < 5e-13
    return a


def signed_hash(n, k):
    z = [F((-1)**i*(i+1), 17) for i in range(2**n)]
    bins = 2**k
    b = sum(z)
    total = F(0)
    for rows in product(range(2**n), repeat=k):
        p = [F(0)]*bins
        for i, v in enumerate(z):
            p[syndrome(rows, i)] += v
        total += sum((v - b/bins)**2 for v in p)
    assert total/2**(n*k) == (1-F(1, bins))*sum(v*v for v in z)
    return 2**(n*k)


def sympl(a, b, n):
    return bits((a >> n) & b) ^ bits((b >> n) & a)


def stab_moment(n, m):
    # Enumera todos los isotrópicos de dimensión m sin repetir bases.
    spaces = {frozenset([0])}
    for _ in range(m):
        following = set()
        for s in spaces:
            for q in range(1, 4**n):
                if q not in s and all(not sympl(q, v, n) for v in s):
                    following.add(s | frozenset(q ^ v for v in s))
        spaces = following
    nwords, bins = 4**n, 4**n // 2**m
    z = [F((-1)**i*(i+1), 13) for i in range(nwords)]
    b = sum(z)
    prob = F(2**m-1, nwords-1)
    assert all(sum(j in s for s in spaces) == len(spaces)*prob for j in range(1, nwords))
    total = F(0)
    for s in spaces:
        cosets = {min(i^v for v in s) for i in range(nwords)}
        assert len(cosets) == bins
        total += sum((sum(z[i^v] for v in s)-b/bins)**2 for i in cosets)
    assert total/len(spaces) == (1-prob)*sum(w*w for w in z)+(prob-F(1,bins))*b*b
    return len(spaces)


if __name__ == "__main__":
    print(spectra(), "espectros codificados y divergencias por diagonalización.")
    print(sum(pilot_checks(n, h, t, x) for n, h, t in
              ((3,[7],1),(4,[13,6],2),(4,[9,6],3)) for x in (0., .025, .125)),
          "resultados de pilotos contrastados con mediciones cuánticas.")
    print(sum(signed_hash(n,k) for n,k in ((2,1),(2,2),(3,1),(3,2),(4,2))),
          "matrices binarias en la identidad con signo.")
    print(sum(stab_moment(n,m) for n,m in ((2,1),(2,2),(3,1),(3,2))),
          "estabilizadores en el segundo momento simpléctico.")
