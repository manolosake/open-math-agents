"""Independent finite-dimensional checks for isotropic-optical-encoder.tex.

Run with Python 3 and NumPy. The full optical calculation uses Fock-space
annihilators and Kraus matrices. The occupation-block calculation is separate.
"""

from fractions import Fraction
from itertools import product
from math import ceil, expm1, hypot, log, log1p, sqrt
import numpy as np


def occupations(total, modes):
    if modes == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in occupations(total - first, modes - 1):
            yield (first,) + rest


def annihilators(k, b):
    outgoing = {r: j for j, r in enumerate(occupations(b - 1, k))}
    incoming = list(occupations(b, k))
    matrices = np.zeros((k, len(outgoing), len(incoming)))
    for column, state in enumerate(incoming):
        for mode, count in enumerate(state):
            if count:
                residual = list(state)
                residual[mode] -= 1
                matrices[mode, outgoing[tuple(residual)], column] = sqrt(count)
    return matrices, incoming


def close(first, second, atol=2e-11):
    np.testing.assert_allclose(first, second, rtol=2e-11, atol=atol)


def excess_and_menu(k, b, strength, tail):
    head = 1 - tail
    light = tail / (k - 1)
    first = head * (1 + strength) / (1 + strength * head)
    cross = strength * sqrt(head * tail / (b * (1 + strength * head)
                                              * (1 + strength * light)))
    last = ((b - 1) * head + light + strength * tail) / (b * (1 + strength * light))
    eigenvalues, vectors = np.linalg.eigh([[first, cross], [cross, last]])
    z = np.abs(vectors[:, -1])
    limits = [weight / (v * v) for v, weight in
              zip(z, [1 + strength * head, (k - 1) * (1 + strength * light)]) if v > 0]
    scale = min(limits)
    bob = sqrt(scale) * z / np.sqrt([1 + strength * head, (k - 1) * (1 + strength * light)])
    coefficient = strength**2 + b - 1 - strength + (b * strength - 1) / (k - 1)
    determinant = tail * ((strength - 1) * (strength + 1) - coefficient * tail)
    excess = determinant / (b * (1 + strength * head) * (1 + strength * light)
                            * (1 - eigenvalues[0])) if eigenvalues[0] < 1 else eigenvalues[1] - 1
    close(1 + excess, eigenvalues[1])
    return excess, scale / (k + strength), bob


def optimize(k, b, strength):
    # The determinant restricts positive excess to this interval. A dense grid
    # locates the best observed peak, then golden-section search refines it.
    coefficient = strength**2 + b - 1 - strength + (b * strength - 1) / (k - 1)
    upper = min(1 - 1 / k, (strength - 1) * (strength + 1) / coefficient)
    if upper == 0:
        return 0.0, 0.0, 1 / (k + strength)
    def value(tail):
        head, light = 1 - tail, tail / (k - 1)
        a = head * (1 + strength) / (1 + strength * head)
        d = ((b - 1) * head + light + strength * tail) / (b * (1 + strength * light))
        cross2 = strength**2 * head * tail / (b * (1 + strength * head) * (1 + strength * light))
        small = (a + d - hypot(a - d, 2 * sqrt(cross2))) / 2
        return tail * ((strength - 1) * (strength + 1) - coefficient * tail) / (
            b * (1 + strength * head) * (1 + strength * light) * (1 - small))
    grid = np.linspace(0, upper, 201)
    peak = max(range(len(grid)), key=lambda i: value(grid[i]))
    low, high = grid[max(0, peak - 1)], grid[min(len(grid) - 1, peak + 1)]
    ratio = (sqrt(5) - 1) / 2
    for _ in range(80):
        left, right = high - ratio * (high - low), low + ratio * (high - low)
        if value(left) < value(right):
            low = left
        else:
            high = right
    chosen = max((0, (low + high) / 2, upper), key=value)
    excess, probability, _ = excess_and_menu(k, b, strength, chosen)
    return excess, chosen, probability


def kraus_result(alice, bob, strength, contraction):
    d = alice.shape[1]
    image = (alice @ bob.T).reshape(-1)  # image of the unnormalized Bell vector
    unnormalized = np.kron(alice @ alice.conj().T, bob @ bob.conj().T)
    unnormalized += strength * np.outer(image, image.conj())
    weight = np.trace(unnormalized).real
    overlap = np.trace(contraction @ unnormalized @ contraction.conj().T).real / weight
    return weight / (d * (d + strength)), overlap


def occupation_value(p, residual, strength, b):
    occupation = np.asarray(residual[:len(p)])
    rdot = p @ occupation
    scale = 1 + strength * p
    direction = np.sqrt(p * (occupation + 1) / scale)
    matrix = np.diag((rdot + p) / scale) + strength * np.outer(direction, direction)
    return np.linalg.eigvalsh(matrix)[-1] / b


def finite_checks():
    rng = np.random.default_rng(20261202)
    random_count = blocks = menus = 0
    for k_out, b, d, strength in [(2, 2, 3, 1.03), (3, 2, 2, 4),
                                   (3, 3, 4, 2), (4, 3, 4, 20), (2, 4, 5, 7)]:
        k = min(k_out, d)
        matrices, fock = annihilators(k_out, b)
        contraction = np.concatenate(matrices, axis=1)
        optimum, _, _ = optimize(k, b, strength)
        for _ in range(50):
            shapes = [(k_out, d), (len(fock), d)]
            a, v = [rng.normal(size=s) + 1j * rng.normal(size=s) for s in shapes]
            a /= np.linalg.norm(a, 2)
            v /= np.linalg.norm(v, 2)
            prob, overlap = kraus_result(a, v, strength, contraction)
            assert 0 < prob < 1 and overlap / b <= 1 + optimum + 1e-11
            random_count += 1
        for _ in range(80):
            p = np.sort(rng.dirichlet(np.ones(k)))[::-1]
            head = (b - 1,) + (0,) * (k_out - 1)
            head_val = occupation_value(p, head, strength, b)
            symmetric = 1 + excess_and_menu(k, b, strength, 1 - p[0])[0]
            for residual in occupations(b - 1, k_out):
                value = occupation_value(p, residual, strength, b)
                assert value <= max(1, head_val) + 1e-11
                blocks += 1
            assert head_val <= max(1, symmetric) + 1e-11
            assert symmetric <= 1 + optimum + 1e-11
        for tail in [0.01, (1 - 1/k) / 2, 1 - 1/k]:
            e, probability, coeff = excess_and_menu(k, b, strength, tail)
            acts = np.zeros((k, k))
            acts[0, 0] = sqrt(1 - tail)
            for i in range(1, k):
                acts[i, i] = sqrt(tail / (k - 1))
            alice = np.zeros((k_out, k), complex)
            alice[:k] = acts
            bob = np.zeros((len(fock), k), complex)
            for i in range(k):
                occ = [0] * k_out
                occ[0] = b - 1
                occ[i] += 1
                bob[fock.index(tuple(occ)), i] = coeff[int(i > 0)]
            prob, overlap = kraus_result(alice, bob, strength, contraction)
            close(np.linalg.norm(bob, 2), 1)
            close(k * prob, probability)
            close(overlap / b, 1 + e)
            close(sum(np.roll(np.diag(acts)**2, j) for j in range(k)), np.ones(k))
            menus += 1
    print(f"Full-space complex product filters: {random_count}; occupation blocks: {blocks}; attaining menus: {menus}.")


def dilution_and_matching():
    decompositions = 0
    for n in range(1, 6):
        x = Fraction(1, 2*n)
        words = list(product([0, 1], repeat=n))
        size = 2**n
        rest = (2 - (1 + x)**n) / size
        assert rest >= 0
        matrix = [[Fraction(int(i == j)) * rest for j in range(size)] for i in range(size)]
        for i, u in enumerate(words):
            for j in range(i+1, size):
                distance = sum(a != b for a, b in zip(u, words[j]))
                entry = x**distance / size
                for s in (i, j):
                    for t in (i, j):
                        matrix[s][t] += entry
        for i, u in enumerate(words):
            for j, v in enumerate(words):
                distance = sum(a != b for a, b in zip(u, v))
                assert matrix[i][j] == x**distance / size
        decompositions += 1
    for d, k, strength in [(8, 3, 5), (7, 2, 8), (5, 4, 3)]:
        vals = np.ones((d, d)) + strength * np.eye(d)
        matching = sum(vals[j*k:(j+1)*k, j*k:(j+1)*k].sum() for j in range(d//k))
        close(matching/vals.sum(), (d//k)*k*(k + strength)/(d*(d + strength)))
    print(f"Exact rational dilution ensembles: {decompositions}; matched-subspace checks: 3.")


def formation_checks():
    rng = np.random.default_rng(319)
    samples = 0
    for k, b in [(2, 3), (3, 2), (2, 1)]:
        mats, _ = annihilators(k, b)
        v = np.concatenate(mats, axis=1).conj().T / sqrt(k+b-1)
        residual_dim = v.shape[1]
        bob_dim = v.shape[0] // k
        close(v.conj().T @ v, np.eye(residual_dim))
        q = np.array([b] + [1]*(k-1))/(k+b-1)
        condensate = v[:, -1].reshape((k, bob_dim))
        close(np.linalg.eigvalsh(condensate @ condensate.conj().T)[::-1], q)
        if b > 1:
            removals, _ = annihilators(k, b-1)
            chi = rng.normal(size=residual_dim) + 1j * rng.normal(size=residual_dim)
            chi /= np.linalg.norm(chi)
            legs = np.array([op @ chi for op in removals])
            one_body = legs @ legs.conj().T / (b-1)
            joined = (v @ chi).reshape((k, bob_dim))
            close(joined @ joined.conj().T, (np.eye(k)+(b-1)*one_body.T)/(k+b-1))
        isometry = np.kron(v, v)
        for _ in range(25):
            joint = rng.normal(size=residual_dim**2) + 1j*rng.normal(size=residual_dim**2)
            joint /= np.linalg.norm(joint)
            psi = (isometry @ joint).reshape(k, bob_dim, k, bob_dim)
            coeff = psi.transpose(0, 2, 1, 3).reshape(k*k, bob_dim*bob_dim)
            schmidt = np.maximum(0, np.linalg.eigvalsh(coeff @ coeff.conj().T))
            for order in [1.2, 2.0, 4.0]:
                v_bound = np.linalg.norm(q, ord=order)**2
                assert np.linalg.norm(schmidt, ord=order) <= v_bound + 2e-12
                for rank in [1, 2]:
                    assert sum(schmidt[-rank:]) <= rank**(1-1/order)*v_bound + 2e-12
            samples += 1
    constant = (0.75*log(0.75/0.55)+0.25*log(0.25/0.45))/log(10)
    assert 0.0372 < constant < 0.03721
    print(f"Two-copy optical range vectors: {samples}; formation lower coefficient: {constant:.12f}.")


def isotropic_bank_checks():
    rng = np.random.default_rng(142682)
    checked = 0
    for dims in [(2, 2), (2, 3), (3, 3)]:
        first, second = dims
        total = first * second
        for _ in range(40):
            tilts = rng.uniform(0, 2, 2)
            tests = []
            normalizer = 1.0
            for dimension, tilt in zip(dims, tilts):
                phi = np.eye(dimension).reshape(-1) / sqrt(dimension)
                tests.append(np.eye(dimension**2) + expm1(tilt)*np.outer(phi, phi))
                normalizer *= 1 + expm1(tilt)/dimension
            operator = np.kron(*tests)
            local = [rng.normal(size=total)+1j*rng.normal(size=total) for _ in range(2)]
            local = [v/np.linalg.norm(v) for v in local]
            state = np.kron(*local).reshape(first, second, first, second)
            state = state.transpose(0, 2, 1, 3).reshape(-1)
            value = np.vdot(state, operator @ state).real
            assert value <= normalizer + 1e-10
            close(operator[0, 0], normalizer)  # locally aligned basis vectors
            checked += 1

    def binary_entropy(z):
        if z == 0 or z == 1:
            return 0.0
        return -z*log(z) - (1-z)*log1p(-z)

    formation = 0
    for dimension in [2, 3, 7, 11, 100, 10**5, 10**12]:
        q = 1/dimension
        fidelities = [q*(1+u) for u in [0.0001, 0.03, 0.4, 1, 5, 8, 50]]
        fidelities += [q+(1-q)*a for a in [0.01, 0.4, 0.9, 1.0]]
        for f in [f for f in fidelities if q < f <= 1]:
            loss = f*log(f/q) + ((1-f)*log1p((q-f)/(1-q)) if f < 1 else 0)
            t = (sqrt((1-q)*f)-sqrt(q*(1-f)))**2
            entropy = binary_entropy(t) + t*log(dimension-1)
            assert 0 < loss and t <= loss + 2e-15
            assert entropy <= 4*loss*(1+log1p(1/loss))
            formation += 1
    print(f"Separable two-pair exponential tests: {checked}; single-pair entropy bounds: {formation}.")


def limits_and_example():
    for k, b in [(2, 2), (5, 3000), (1800, 2), (100, 100)]:
        eps = 1e-5
        value, _, _ = optimize(k, b, 1 + eps)
        coefficient = (k-1)/(2*k*(b-1))
        assert abs(value/(coefficient*eps**2)-1) < 8*eps
    for r in [0.25, 1.0, 3.0]:
        for c in [0.4, 1.0, 2.0]:
            k = 10**7
            b = round((k-1)/r)
            e, _, _ = optimize(k, b, c*k)
            assert abs(e-r*c/(1+c)) < 0.003
    k, b, strength = 100, 100, 200
    e, tail, probability = optimize(k, b, strength)
    print(f"K=b=100, M=200: m={1+e:.10f}, head={1-tail:.10f}, directional success={probability:.10f}.")
    # Work with 2**(-n) so the global Bell fidelity is representable for n=533.
    x = 0.01
    n = ceil(log(2*k) / log1p(x))
    inverse_d = 2**(-n)
    s = expm1(n*log1p(x)) + 1
    actual_strength = (s-inverse_d)/(1-s*inverse_d)
    e, tail, direction = optimize(k, b, actual_strength)
    d = 2**n
    matched = ((d//k)*k/d) * (k+actual_strength)/(d+actual_strength)
    print(f"x=.01, n={n}, K=b=100: m={1+e:.10f}, p={matched*direction:.6e} before dilution.")
    assert e > 0.5
    exponent = 61138877 / 16777216
    print(f"Finite-batch exponents: nu={(exponent-2)/(exponent-1):.12f}, log power={exponent/(exponent-1):.12f}.")


if __name__ == "__main__":
    finite_checks()
    dilution_and_matching()
    formation_checks()
    isotropic_bank_checks()
    limits_and_example()
