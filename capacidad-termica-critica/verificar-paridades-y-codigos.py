"""Reproducir los espectros de paridad y los umbrales de bloque de la nota.

Requiere Python 3 y NumPy. El cálculo de Gamma usa la identidad con la
probabilidad de Poisson, independiente del límite normal del texto.
"""
from functools import lru_cache
from itertools import product
from math import ceil, comb, exp, factorial, lgamma, log, prod, sqrt
from statistics import NormalDist

import numpy as np


@lru_cache(maxsize=None)
def optical_entry(a, b, c, d, h, j, scale):
    """Elemento de la fuente antes de transponer, por el núcleo de Husimi."""
    if a - b != c - d:
        return 0.0
    value = 0.0
    for p in range(min(a, b) + 1):
        u, v = a - p, b - p
        q = c - u
        if q < 0 or d - v != q:
            continue
        value += h ** (u + v) * j ** (p + q) / prod(
            factorial(n) for n in (u, v, p, q)
        )
    return scale * sqrt(prod(factorial(n) for n in (a, b, c, d))) * value


def verify_parities():
    checked = 0
    max_error = 0.0
    for s in (0.0, 0.03125, 0.125):
        nmean = 1 - 1.5 * s
        corr = 1 - s
        denom = (1 + nmean) ** 2 - corr ** 2
        h, j, scale = 1 - (1 + nmean) / denom, corr / denom, 1 / denom
        a = (5 * (1 - s) - 1) / (5 * (1 - s) + 1)
        b = s / (2 - s)
        assert abs(scale - (1 - a) * (1 + b)) < 1e-14
        assert abs(j - h - b) < 1e-14
        for dim in (1, 2, 3):
            for totals in product(range(4), repeat=dim):
                basis = list(product(*(range(n + 1) for n in totals)))
                for sign in (1, -1):
                    block = [x for x in basis if (-1) ** sum(x) == sign]
                    if not block:
                        continue
                    matrix = np.empty((len(block), len(block)))
                    for row, v in enumerate(block):
                        for col, w in enumerate(block):
                            # Bob has v photons on the left, w on the right.
                            matrix[row, col] = prod(
                                optical_entry(n - x, y, n - y, x, h, j, scale)
                                for n, x, y in zip(totals, v, w)
                            )
                    predicted = []
                    for u in basis:
                        v = tuple(n - z for n, z in zip(totals, u))
                        if u > v or (u == v and sign < 0):
                            continue
                        f = a ** sum(u) * (-b) ** sum(v)
                        g = a ** sum(v) * (-b) ** sum(u)
                        predicted.append(scale ** dim * (f + g) / 2)
                    assert len(predicted) == len(block)
                    error = max(abs(np.linalg.eigvalsh(matrix) - np.sort(predicted)))
                    max_error = max(max_error, error)
                    assert error < 1e-12
                    checked += 1
    print(f"Bloques de paridad: {checked}. Máx. error espectral {max_error:.3g}.")


def verify_loss():
    checked = 0
    for delta in (0.0, 0.03, 0.125):
        loss = 1 - 1 / (2 - delta)
        laws = [
            [comb(n, k) * loss**k * (1 - loss)**(n-k) for k in range(n + 1)]
            for n in range(41)
        ]
        for n, p in enumerate(laws):
            for m, q in enumerate(laws[:n]):
                affinity = sum(sqrt(x * y) for x, y in zip(p, q))
                gap = loss * (n - m) ** 2 / (
                    4 * (1 - loss) * (n + m) + 2 * loss * (n - m) ** 2
                )
                assert 1 - affinity >= gap - 1e-13
                assert gap >= 1 / (5 * (n + m + 1)) - 1e-13
                checked += 1
    print(f"Pares de leyes binomiales: {checked}.")


def gamma_cdf(n, z):
    """F_Gamma(n,1)(z) = 1 - P(Poisson(z) < n), para n entero."""
    if z <= 0:
        return 0.0
    k0 = min(int(z), n - 1)
    center = exp(k0 * log(z) - z - lgamma(k0 + 1))
    mass, term = center, center
    for k in range(k0, 0, -1):
        term *= k / z
        mass += term
        if term < 1e-17 * mass:
            break
    term = center
    for k in range(k0 + 1, n):
        term *= z / k
        mass += term
        if term < 1e-17 * mass:
            break
    return max(0.0, min(1.0, 1 - mass))


@lru_cache(maxsize=None)
def gamma_quantile(n, u):
    lo, hi = 0.0, 2.0 * n + 8
    while gamma_cdf(n, hi) < u:
        hi *= 2
    for _ in range(52):
        mid = (lo + hi) / 2
        if gamma_cdf(n, mid) < u:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def excess(n, delta, probability, fidelity):
    def inverse_roc(u):
        return gamma_cdf(n, (1 - delta) * gamma_quantile(n, u))
    return inverse_roc(probability * fidelity) + inverse_roc(
        1 - probability * (1 - fidelity)
    ) - 1


def min_budget(delta, probability, fidelity):
    lo, hi = 0, 1
    while excess(hi, delta, probability, fidelity) > 0:
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if excess(mid, delta, probability, fidelity) > 0:
            lo = mid
        else:
            hi = mid
    assert excess(hi, delta, probability, fidelity) < -1e-9
    if hi > 1:
        assert excess(hi - 1, delta, probability, fidelity) > 1e-9
    return hi


def verify_gaussian_tests():
    # La prueba de homodino se reduce, para 2k muestras, a una cola binomial.
    for k in range(1, 80):
        p = 1 / 6
        error = sum(comb(2*k-1, j) * p**j * (1-p)**(2*k-1-j)
                    for j in range(k, 2*k))
        assert error <= (sqrt(5) / 3) ** (2*k) / 2 + 1e-15
    for q in (0.1, 0.45, 0.5, 0.9, 0.95):
        assert abs(gamma_quantile(1, q) + log(1 - q)) < 2e-14
    for n in (1, 2, 5, 20):
        z = n + 0.37
        finite = 1 - exp(-z) * sum(z**k / factorial(k) for k in range(n))
        assert abs(gamma_cdf(n, z) - finite) < 1e-13
    for p in (0.5, 1.0):
        f = 0.9
        normal = NormalDist()
        coeff = ((normal.inv_cdf(p*f) - normal.inv_cdf(p*(1-f))) / 2) ** 2
        limits = [min_budget(d, p, f) for d in (0.10, 0.05, 0.02)]
        print(f"p={p:.1f}, f={f:.1f}: liminf n*delta^2 >= {coeff:.9f}; "
              f"mínimos necesarios a 0.10, 0.05 y 0.02: {limits}.")


def entropy(probabilities):
    p = np.array(probabilities)
    p = p[p > 1e-14]
    return float(-p @ np.log2(p))


def matrix_log2(matrix):
    values, vectors = np.linalg.eigh(matrix)
    assert min(values) > 0
    return (vectors * np.log2(values)) @ vectors.T


def verify_partial_readouts():
    checked = 0
    for s in (0.0, 0.125):
        a = (5 * (1 - s) - 1) / (5 * (1 - s) + 1)
        b = s / (2 - s)
        h, j = (a-b)/2, (a+b)/2
        source = np.diag([1.0, h, h, h*h+j*j])
        source[0, 3] = source[3, 0] = j
        source /= np.trace(source)
        margin = np.array([source[0, 0]+source[1, 1],
                           source[2, 2]+source[3, 3]])
        observable = matrix_log2(source) - np.diag(np.repeat(np.log2(margin), 2))
        mean = np.trace(source @ observable)
        assert mean < 0
        centered = observable - np.eye(4)*mean
        var = np.trace(source @ np.linalg.matrix_power(centered, 2))
        fourth = np.trace(source @ np.linalg.matrix_power(centered, 4))
        # Eigenvectors within each sector of the number difference.
        records = []
        for z, idx in ((0, [0, 3]), (1, [1]), (-1, [2])):
            vals, vec = np.linalg.eigh(source[np.ix_(idx, idx)])
            for col, val in enumerate(vals):
                diagonal = np.zeros(4)
                diagonal[idx] = vec[:, col]**2
                diagonal = diagonal.reshape(2, 2)
                records.append((val, z, diagonal.sum(axis=1), diagonal.sum(axis=0)))
        for n in range(1, 5):
            words = []
            for row in product(records, repeat=n):
                p = prod(x[0] for x in row)
                z = tuple(x[1] for x in row)
                ma, mb = np.array([1.0]), np.array([1.0])
                for _, _, va, vb in row:
                    ma, mb = np.kron(ma, va), np.kron(mb, vb)
                words.append((p, z, ma, mb))
            def label(z, which):
                if which == 0:
                    return ()
                if which == 1:
                    return sum(z) % 2
                if which == 2:
                    return z
                first = sum(z) % 2
                return first, z[0] if first else z[-1]
            for which in range(4):
                groups = {}
                for p, z, ma, mb in words:
                    groups.setdefault(label(z, which), []).append((p, ma, mb))
                credited, flag_probs = 0.0, []
                for rows in groups.values():
                    prob = sum(row[0] for row in rows)
                    flag_probs.append(prob)
                    total = entropy([row[0]/prob for row in rows])
                    a_marg = sum(row[0]*row[1] for row in rows)/prob
                    b_marg = sum(row[0]*row[2] for row in rows)/prob
                    credited += prob*max(0, entropy(a_marg)-total, entropy(b_marg)-total)
                debit = entropy(flag_probs)
                bound = 2*(n*fourth+3*n*(n-1)*var**2)/(n*abs(mean))**3
                assert credited-debit <= bound + 1e-11
                if which == 2:
                    gross_mc = n*(entropy(np.diag(source))-entropy(np.linalg.eigvalsh(source)))
                    assert abs(credited-gross_mc) < 1e-11
                checked += 1
    print(f"Lecturas parciales y saldos entrópicos: {checked}.")


if __name__ == "__main__":
    verify_parities()
    verify_loss()
    verify_gaussian_tests()
    verify_partial_readouts()

