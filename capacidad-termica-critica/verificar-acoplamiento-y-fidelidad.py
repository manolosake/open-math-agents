"""Contrasta el instrumento físico, su comparador y el presupuesto adaptativo."""

from fractions import Fraction
from itertools import product
from math import exp, sqrt

import numpy as np


SIGNS = (1, -1)
KAPPA = 150
TOL = 2e-12


def weights(x, reference):
    half = Fraction(1, 2)
    sixth = Fraction(1, 6)
    if reference:
        return {
            1: (half + x * sixth, sixth + x * half, (1 + x) * sixth),
            -1: ((1 - x) * sixth, (1 - x) * half, (1 - x) * sixth),
        }
    major = (1 + x) * half
    minor = (1 - x) * sixth
    return {1: (major, minor, minor), -1: (minor, major, minor)}


def check_weights():
    baseline = weights(Fraction(0), reference=False)
    for x in (Fraction(0), Fraction(1, 1000), Fraction(1, 19), Fraction(1, 4)):
        real = weights(x, reference=False)
        reference = weights(x, reference=True)
        assert reference[1] == tuple(a + x * b for a, b in zip(baseline[1], baseline[-1]))
        assert reference[-1] == tuple((1 - x) * b for b in baseline[-1])
        for sign in SIGNS:
            u, _, b = real[sign]
            ur, _, br = reference[sign]
            assert u + b == ur + br
            assert min(*real[sign], *reference[sign]) >= Fraction(1, 8)
            assert all(abs(a - c) <= x for a, c in zip(real[sign], reference[sign]))
    print("Tabla de coeficientes, comprobación racional exacta.")


def matrix_function(matrix, f):
    values, vectors = np.linalg.eigh(matrix)
    return (vectors * f(values)) @ vectors.conj().T


def memory_generators(local_a, local_b):
    return np.kron(local_a, np.eye(len(local_b))), np.kron(np.eye(len(local_a)), local_b)


def operator_norm(matrix):
    return np.linalg.norm(matrix, ord=2)


def rotate_column(source, target):
    source_unit = source / np.linalg.norm(source)
    target_unit = target / np.linalg.norm(target)
    cosine = source_unit @ target_unit
    sine = source_unit[0] * target_unit[1] - source_unit[1] * target_unit[0]
    rotate = np.array([[cosine, -sine], [sine, cosine]])
    np.testing.assert_allclose(rotate @ source, target, atol=TOL, rtol=0)
    return rotate


def aligned_instruments(x, left, right):
    minus = (right - left) / 2
    plus = (right + left) / 2
    c_minus = matrix_function(minus, np.cos)
    c_plus = matrix_function(plus, np.cos)
    d_minus = matrix_function(minus, np.sin)
    d_plus = matrix_function(plus, np.sin)
    instruments = [{}, {}]
    real = weights(x, reference=False)
    comparison = weights(x, reference=True)
    for sign in SIGNS:
        u, v, b = real[sign]
        ur, vr, br = comparison[sign]
        qu = np.array([sqrt(u), sqrt(b)])
        qr = np.array([sqrt(ur), sqrt(br)])
        rotate = rotate_column(qr, qu)
        c_real = np.stack([qu[0] * c_minus, qu[1] * c_plus])
        c_reference = np.stack([qr[0] * c_minus, qr[1] * c_plus])
        c_reference = np.einsum("ab,bij->aij", rotate, c_reference)
        instruments[0][sign] = [*c_real, sqrt(v) * d_minus, sqrt(b) * d_plus]
        instruments[1][sign] = [*c_reference, sqrt(vr) * d_minus, sqrt(br) * d_plus]
    return instruments


def physical_instrument(x, left, right):
    """Construye Kraus a partir de la mezcla de cinco vectores de la sonda."""
    dim = len(left)
    identity = np.eye(dim)
    unitary_a = matrix_function(left, lambda eigen: np.exp(-1j * eigen))
    unitary_b = matrix_function(right, lambda eigen: np.exp(1j * eigen))
    correction = matrix_function((right - left) / 2, lambda eigen: np.exp(-1j * eigen))
    controlled = [identity, unitary_b, unitary_a, unitary_a @ unitary_b]
    zeta = (1 + 2 * x) / 3
    results = {}
    for alice, bob in product(SIGNS, repeat=2):
        amplitudes = [1, bob, alice, alice * bob]
        bell = correction @ (identity + alice * bob * controlled[3]) / (2 * sqrt(2))
        mixed = [
            correction @ gate * (sign * sqrt((1 - zeta) / 4) / 2)
            for gate, sign in zip(controlled, amplitudes)
        ]
        results[(alice, bob)] = [sqrt(zeta) * bell, *mixed]
    return results


def apply_kraus(kraus, rho):
    return sum(k @ rho @ k.conj().T for k in kraus)


def paired_separable_profile(probabilities):
    comparison = probabilities.copy()
    target = int(np.argmax(probabilities))
    excess = max(0.0, 2 * probabilities[target] - 1)
    comparison[target] -= excess / 2
    comparison[target ^ 2] += excess / 2
    return comparison


def check_anisotropic_profiles(rng):
    left, right = memory_generators(
        arbitrary_hermitian(rng, 2, 0.7), arbitrary_hermitian(rng, 2, 0.4)
    )
    t = (operator_norm(left) + operator_norm(right)) / 2
    w = min(1, t**2)
    strength = (right - left) / 2
    phase = (right + left) / 2
    c_minus, d_minus = matrix_function(strength, np.cos), matrix_function(strength, np.sin)
    c_plus, d_plus = matrix_function(phase, np.cos), matrix_function(phase, np.sin)
    identity = np.eye(len(left))
    first = matrix_function(left, lambda eigen: np.exp(-1j * eigen))
    second = matrix_function(right, lambda eigen: np.exp(1j * eigen))
    correction = matrix_function(strength, lambda eigen: np.exp(-1j * eigen))
    examples = [
        np.array([0.57, 0.43, 0, 0]),
        np.array([0.12, 0.13, 0.69, 0.06]),
        np.array([0.11, 0.61, 0.20, 0.08]),
        np.array([0.0, 0.0, 0.0, 1.0]),
    ]
    for p in examples:
        q = paired_separable_profile(p)
        assert max(q) <= 0.5 + TOL
        d2 = np.sum((np.sqrt(p) - np.sqrt(q))**2)
        t0 = int(np.argmax(p))
        x = 2 * p[t0] - 1
        assert d2 <= x**2 / 8 + x**2 / (2 * (p[t0 ^ 2] + x)) + TOL
        aligned_p, aligned_q = [], []
        for sign in SIGNS:
            j = 0 if sign == 1 else 1
            c_indices = [j, j ^ 2]
            d_indices = [j ^ 1, j ^ 3]
            cp, cq = np.sqrt(p[c_indices]), np.sqrt(q[c_indices])
            assert abs(cp @ cp - cq @ cq) < TOL
            rotation = np.eye(2) if np.linalg.norm(cq) == 0 else rotate_column(cq, cp)
            real = [
                cp[0] * c_minus, cp[1] * c_plus,
                sqrt(p[d_indices[0]]) * d_minus, sqrt(p[d_indices[1]]) * d_plus,
            ]
            reference = [
                *np.einsum("ab,bij->aij", rotation, [cq[0] * c_minus, cq[1] * c_plus]),
                sqrt(q[d_indices[0]]) * d_minus, sqrt(q[d_indices[1]]) * d_plus,
            ]
            aligned_p.extend(real)
            aligned_q.extend(reference)

            for eigen in SIGNS:
                bell = correction @ (identity + sign * eigen * first @ second) / 2
                shifted = correction @ (sign * second + eigen * first) / 2
                expected_bell = c_minus if eigen == sign else -1j * d_minus
                expected_shifted = sign * (c_plus if eigen == sign else 1j * d_plus)
                np.testing.assert_allclose(bell, expected_bell, atol=TOL, rtol=0)
                np.testing.assert_allclose(shifted, expected_shifted, atol=TOL, rtol=0)
        v, vt = np.concatenate(aligned_p), np.concatenate(aligned_q)
        loss = identity - v.conj().T @ vt
        np.testing.assert_allclose(
            loss, (v - vt).conj().T @ (v - vt) / 2, atol=TOL, rtol=0
        )
        assert operator_norm(loss) <= 16 * w * d2 + TOL
    print("Perfiles anisótropos, incluidos ceros exactos, comprobados.")

def arbitrary_hermitian(rng, dim, scale):
    raw = rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim))
    hermitian = (raw + raw.conj().T) / 2
    return scale * hermitian / operator_norm(hermitian)


def check_maps(rng):
    for x, scale in product((0.003, 0.15, 0.25), (0, 0.0008, 0.31, 1.3, 2.3)):
        left, right = memory_generators(
            arbitrary_hermitian(rng, 3, scale),
            arbitrary_hermitian(rng, 2, 0.6 * scale),
        )
        strength = min(1, ((operator_norm(left) + operator_norm(right)) / 2)**2)
        phys = physical_instrument(x, left, right)
        base = physical_instrument(0, left, right)
        actual, shadow = aligned_instruments(x, left, right)

        # Usa toda la base matricial, incluidos los términos fuera de la diagonal.
        dim = len(left)
        for i, j in product(range(dim), repeat=2):
            matrix = np.zeros((dim, dim), dtype=complex)
            matrix[i, j] = 1
            for sign in SIGNS:
                from_physics = apply_kraus(phys[(1, sign)] + phys[(-1, -sign)], matrix)
                from_formula = apply_kraus(actual[sign], matrix)
                np.testing.assert_allclose(from_physics, from_formula, atol=TOL, rtol=0)
                plus = apply_kraus(base[(1, 1)] + base[(-1, -1)], matrix)
                minus = apply_kraus(base[(1, -1)] + base[(-1, 1)], matrix)
                from_resampling = plus + x * minus if sign == 1 else (1 - x) * minus
                np.testing.assert_allclose(
                    from_resampling, apply_kraus(shadow[sign], matrix), atol=TOL, rtol=0
                )

        v = np.concatenate(actual[1] + actual[-1], axis=0)
        vt = np.concatenate(shadow[1] + shadow[-1], axis=0)
        ident = np.eye(dim)
        np.testing.assert_allclose(v.conj().T @ v, ident, atol=TOL, rtol=0)
        np.testing.assert_allclose(vt.conj().T @ vt, ident, atol=TOL, rtol=0)
        loss = ident - v.conj().T @ vt
        difference = v - vt
        stable = difference.conj().T @ difference / 2
        np.testing.assert_allclose(loss, stable, atol=TOL, rtol=0)
        assert operator_norm(stable) <= KAPPA * x**2 * strength + TOL
    print("Compuertas directas y operadores de Kraus coinciden en toda la base matricial.")
    print("Pérdida autoadjunta y cota cuadrática comprobadas para controles desiguales.")


def squared_norm(vector):
    return float(np.vdot(vector, vector).real)


def check_adaptive_budget(rng):
    x = 0.21
    initial = np.array([[1.0], [0.0], [0.0], [0.0]])
    records = [((), initial, initial, 1.0, 0.0)]
    expected = 0.0
    for step in range(5):
        updated = []
        for history, a, b, discount, spent in records:
            if history[:2] == (1, -1):
                updated.append((history, a, b, discount, spent))
                continue
            angle = 0.07 * (1 + step + history.count(-1))
            left, right = memory_generators(
                arbitrary_hermitian(rng, 2, angle),
                arbitrary_hermitian(rng, 2, 0.6 * angle),
            )
            strength = min(1, ((operator_norm(left) + operator_norm(right)) / 2)**2)
            actual, shadow = aligned_instruments(x, left, right)
            expected += strength * squared_norm(a)
            discount *= 1 + KAPPA * x**2 * strength
            for sign in SIGNS:
                ar = np.concatenate([k @ a for k in actual[sign]], axis=1)
                br = np.concatenate([k @ b for k in shadow[sign]], axis=1)
                updated.append((history + (sign,), ar, br, discount, spent + strength))
        records = updated
    assert abs(sum(squared_norm(a) for _, a, _, _, _ in records) - 1) < TOL
    assert abs(sum(squared_norm(b) for _, _, b, _, _ in records) - 1) < TOL
    error = sum(squared_norm(a - b) for _, a, b, _, _ in records)
    discounted = sum(squared_norm(a - b) / discount for _, a, b, discount, _ in records)
    cap = max(spent for _, _, _, _, spent in records)
    assert discounted <= 3 * KAPPA * x**2 * expected + TOL
    assert error <= 3 * KAPPA * exp(KAPPA * x**2 * cap) * x**2 * expected + TOL
    print("Árbol adaptativo coherente con paradas comprobado.")


def main():
    rng = np.random.default_rng(20261130)
    check_weights()
    check_maps(rng)
    check_anisotropic_profiles(rng)
    check_adaptive_budget(rng)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Ejecuta el verificador sin -O para conservar las comprobaciones.")
    main()
