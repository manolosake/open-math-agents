"""Check the four-pair Bell spectrum, partial-transpose kernels and projections."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random


def words(label, count):
    return tuple((label >> (2 * i)) & 3 for i in range(count))


def pack(labels):
    return sum(letter << (2 * i) for i, letter in enumerate(labels))


def symplectic(left, right):
    pairs = (left & (right >> 1)) ^ (right & (left >> 1))
    return (pairs & 0x55555555).bit_count() % 2


def sign(label, count):
    return (-1) ** words(label, count).count(3)


def raw_weights(x):
    return (1 + x) / 2, (1 - x) / 6


def check_four_pairs():
    xxxx, zzzz = pack((1, 1, 1, 1)), pack((2, 2, 2, 2))
    logical_x = [pack(u) for u in [(1, 1, 0, 0), (1, 0, 1, 0)]]
    logical_z = [pack(u) for u in [(2, 0, 2, 0), (2, 2, 0, 0)]]
    spectrum = [Counter() for _ in range(16)]
    for error in range(256):
        if symplectic(error, xxxx) or symplectic(error, zzzz):
            continue
        label = pack(symplectic(error, z) + 2 * symplectic(error, x)
                     for x, z in zip(logical_x, logical_z))
        spectrum[label][words(error, 4).count(0)] += 1

    assert spectrum[0] == {4: 1, 0: 3}
    for label in range(1, 16):
        expected = {2: 2, 0: 2} if sign(label, 2) > 0 else {1: 4}
        assert spectrum[label] == expected
    for x in [Q(0), Q(1, 100), Q(1, 4), Q(2, 3), Q(1)]:
        a, b = raw_weights(x)
        mass = [
            sum(count * a**k * b**(4-k) for k, count in counts.items())
            for counts in spectrum
        ]
        p0 = sum(mass)
        if x == 0:
            for site in [0, 1]:
                marginal = [sum(w for i, w in enumerate(mass)
                                if words(i, 2)[site] == j) / p0 for j in range(4)]
                assert max(marginal) == Q(17, 42)
        alpha, beta, gamma = b**2 * (a+b)**2, b**2 * (a-b)**2, (a*a-b*b)**2
        assert all(w == alpha + beta * sign(i, 2) + (gamma if i == 0 else 0)
                   for i, w in enumerate(mass))
        assert p0 == a**4+18*a*a*b*b+24*a*b**3+21*b**4
        passed = [sum(mass[pack((first, retained))] for first in [0, 3])
                  for retained in range(4)]
        expected = (2+x)**2 * (1+2*x*x) / 27
        assert sum(passed) == gamma + 8*alpha == expected
        assert 2*passed[0] - expected == gamma - 4*alpha == x*(2+x)**3/27
        assert passed[1] == passed[2] == passed[3]
        assert 2*passed[0] / expected - 1 == (2*x+x*x) / (1+2*x*x)


def transpose(mass, count):
    return [
        sum(sign(w ^ e, count) * value for e, value in enumerate(mass)) / (2**count)
        for w in range(len(mass))
    ]


def bell_update(mass, x, pauli, bit):
    a, b = raw_weights(x)
    return [
        (a if symplectic(i, pauli) == bit else b)*value + b*mass[i ^ pauli]
        for i, value in enumerate(mass)
    ]


def transpose_update(mass, count, x, pauli, bit):
    stay, other = (2+x)/6, -x/2
    q = words(pauli, count).count(3) % 2
    return [
        stay*value + (stay if symplectic(i, pauli) == (bit ^ q) else other)*mass[i ^ pauli]
        for i, value in enumerate(mass)
    ]


def check_transpose():
    rng = Random(17849)
    for count in (1, 2, 3):
        dim = 4**count
        for x in (Q(0), Q(1, 9), Q(3, 4)):
            mass = [Q(rng.randrange(100), 71) for _ in range(dim)]
            pt = transpose(mass, count)
            assert transpose(pt, count) == mass
            chosen = range(1, dim) if count < 3 else rng.sample(range(1, dim), 15)
            for pauli, bit in product(chosen, (0, 1)):
                assert transpose(bell_update(mass, x, pauli, bit), count) == \
                    transpose_update(pt, count, x, pauli, bit)


def check_adaptive_tangent():
    rng = Random(847)
    for count, depth in ((1, 10), (2, 9), (3, 7)):
        dim = 4**count
        # In the Bell labeling used here, the PT singlet carries label 3.
        ref = [Q(1, 3**count) if 3 not in words(i, count) else Q(0)
               for i in range(dim)]
        derivative = [ref[i] * Q(count, 2) if ref[i] else
                      -Q(1, 2*3**(count-1)) if words(i, count).count(3) == 1 else Q(0)
                      for i in range(dim)]
        frontier = [(ref, derivative)]
        reference_expansions = Q(0)
        for _ in range(depth):
            children = []
            for mass, gradient in frontier:
                pauli = rng.randrange(1, dim)
                for bit in (0, 1):
                    q = words(pauli, count).count(3) % 2
                    branch = transpose_update(mass, count, Q(0), pauli, bit)
                    derivative_of_kernel = [
                        value/6 + (Q(1, 6) if symplectic(i, pauli) == (bit ^ q)
                                   else -Q(1, 2))*mass[i ^ pauli]
                        for i, value in enumerate(mass)
                    ]
                    delta = transpose_update(gradient, count, Q(0), pauli, bit)
                    children.append((branch, [a+b for a, b in zip(delta, derivative_of_kernel)]))
                    old_support = sum(v > 0 for v in mass)
                    assert sum(v > 0 for v in branch) >= old_support
                    if sum(v > 0 for v in branch) > old_support:
                        reference_expansions += sum(branch)
            frontier = children
            assert sum(sum(ref) for ref, _ in frontier) == 1
            assert sum(sum(grad) for _, grad in frontier) == 0
        # Twice the negative mass outside reference support bounds any
        # permissible terminal effect, including arbitrary adaptive processing.
        score = sum(-2*d for mass, grad in frontier
                    for p, d in zip(mass, grad) if not p and d < 0)
        assert score <= count + 3*reference_expansions
        assert reference_expansions <= dim - 3**count


def check_finite_excess_hybrid():
    rng = Random(7027)
    for count, depth, x in ((1, 8, Q(1, 60)), (2, 7, Q(1, 9)), (3, 6, Q(3, 8))):
        dim = 4**count
        a, b = raw_weights(x)
        bell = [a**words(i, count).count(0) * b**(count-words(i, count).count(0))
                for i in range(dim)]
        ref = [Q(1, 3**count) if 3 not in words(i, count) else Q(0)
               for i in range(dim)]
        frontier = [(ref, transpose(bell, count), ref)]
        substitutions = Q(0)
        expansions = Q(0)
        for _ in range(depth):
            children = []
            for base, real, comparison in frontier:
                pauli = rng.randrange(1, dim)
                supports = [transpose_update(base, count, Q(0), pauli, bit)
                            for bit in (0, 1)]
                grows = [sum(v > 0 for v in child) > sum(v > 0 for v in base)
                         for child in supports]
                trigger = any(grows)
                if trigger:
                    substitutions += sum(real)
                for bit, next_base in enumerate(supports):
                    next_real = transpose_update(real, count, x, pauli, bit)
                    mode = Q(0) if trigger else x
                    next_comparison = transpose_update(comparison, count, mode, pauli, bit)
                    assert all(v >= 0 for v in transpose(next_comparison, count))
                    assert all(v == 0 for w, v in zip(next_base, next_comparison) if not w)
                    assert sum(next_real) >= 2*b*sum(real)
                    if grows[bit]:
                        expansions += sum(next_real)
                    children.append((next_base, next_real, next_comparison))
            frontier = children
        diff = sum(abs(w)
                   for _, real, cmp in frontier
                   for w in transpose([u-v for u, v in zip(real, cmp)], count))
        assert (1-x)/3 == 2*b
        assert substitutions*2*b <= expansions <= dim-3**count
        assert diff <= x*(count+substitutions) <= x*(count+3*(dim-3**count)/(1-x))


def check_complex_filters():
    import numpy as np

    d = 4
    eye = np.eye(d*d)
    swap = eye.reshape(d, d, d, d).transpose(1, 0, 2, 3).reshape(d*d, d*d)
    phi = np.outer(np.eye(d).ravel(), np.eye(d).ravel()) / d
    phi2 = np.outer(np.eye(2).ravel(), np.eye(2).ravel()) / 2
    witness = 2*phi2-np.eye(4)
    marginals = []
    for direction in (-1, 1):
        basis = np.array([[1, direction*1j, 0, 0], [0, 0, 1, direction*1j]]) / np.sqrt(2)
        filt = np.kron(basis, basis.conj())
        marginals.append((filt @ phi @ filt.conj().T,
                          filt @ swap @ filt.conj().T,
                          filt @ eye @ filt.conj().T))
    for p, s, i in marginals:
        assert np.allclose(p, phi2/2)
        assert np.allclose(s, 0)
        assert np.allclose(i, np.eye(4))
    rng = np.random.default_rng(8036)
    for x in (0.0, 0.1, 0.7):
        a, b = raw_weights(x)
        alpha, beta, gamma = b*b*(a+b)**2, b*b*(a-b)**2, (a*a-b*b)**2
        rho = alpha*eye + beta*swap + gamma*phi
        limit = (gamma-d*alpha)/(gamma+2*d*alpha)
        for _ in range(40):
            left, right = (rng.standard_normal((2, d)) + 1j*rng.standard_normal((2, d))
                           for _ in range(2))
            filt = np.kron(left, right)
            out = filt @ rho @ filt.conj().T
            tested = np.trace(witness @ out).real
            assert tested <= limit*np.trace(out).real + 1e-12


if __name__ == "__main__":
    check_four_pairs()
    check_transpose()
    check_adaptive_tangent()
    check_finite_excess_hybrid()
    check_complex_filters()
    print("Four-pair spectrum, PT kernels, adaptive comparison and complex filters verified.")
