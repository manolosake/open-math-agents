"""Check the two-qutrit measurement by direct density matrices. Requires NumPy."""

from fractions import Fraction
from math import comb, log, sqrt
import numpy as np


def require_close(value, target):
    np.testing.assert_allclose(value, target, rtol=0, atol=2e-12)


def swap(dim):
    return np.eye(dim * dim).reshape(dim, dim, dim, dim).transpose(
        0, 1, 3, 2
    ).reshape(dim * dim, dim * dim)


def symmetric_bases():
    ident = np.eye(9).reshape(3, 3, 9)
    even = []
    for i in range(3):
        for j in range(i, 3):
            even.append(ident[i, i] if i == j else (ident[i, j] + ident[j, i]) / sqrt(2))
    odd = []
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        odd.append((ident[j, k] - ident[k, j]) / sqrt(2))
    return np.column_stack(even), np.column_stack(odd)


def partial_transpose(state, dim_a, dim_b):
    return state.reshape(dim_a, dim_b, dim_a, dim_b).transpose(
        0, 3, 2, 1
    ).reshape(state.shape)


def paired_copies(state):
    return np.kron(state, state).reshape((3,) * 8).transpose(
        0, 2, 1, 3, 4, 6, 5, 7
    ).reshape(81, 81)


def check_quantum_matrices():
    sym, alt = symmetric_bases()
    unit = np.eye(3)
    bell = unit.reshape(-1) / sqrt(3)
    phi = np.outer(bell, bell)
    even_odd = np.kron(sym, alt)
    odd_even = np.kron(alt, sym)
    trace_maps = [np.kron(unit[i:i+1], unit) @ sym for i in range(3)]
    require_close(sum(k.T @ k for k in trace_maps), np.eye(6))
    kernel_basis = np.column_stack([
        sum(np.kron(k.T @ unit[j], unit[j]) for j in range(3)) / sqrt(2)
        for k in trace_maps
    ])
    require_close(kernel_basis.T @ kernel_basis, unit)
    projector = kernel_basis @ kernel_basis.T
    for v in [unit[0], np.array([1, 1j, -2]) / sqrt(6)]:
        singular = np.linalg.svd((kernel_basis @ v).reshape(6, 3), compute_uv=False)
        require_close(singular**2, [0.5, 0.25, 0.25])

    for y in [0, .001, .01, .2, .399, .4, .401, .8, 1.5, 1.999]:
        fidelity = (1 + y) / 3
        a = (1 - fidelity) / 8
        b = (fidelity - a) / 3
        rho = a * np.eye(9) + 3 * b * phi
        full = paired_copies(rho)
        purity = np.trace(rho @ rho)
        opposite = even_odd.T @ full @ even_odd
        other = odd_even.T @ full @ odd_even
        weight = (1 - purity) / 4
        require_close(np.trace(opposite), weight)
        require_close(other.reshape(3, 6, 3, 6).transpose(1, 0, 3, 2).reshape(18, 18), opposite)
        pt = partial_transpose(opposite, 6, 3)
        require_close(pt, a * (a + b) * np.eye(18) - 2 * a * b * projector)
        rank_two = kernel_basis[:, 0].reshape(6, 3)
        left, sv, right = np.linalg.svd(rank_two, full_matrices=False)
        witness = ((left[:, :2] * sv[:2]) @ right[:2]).reshape(-1)
        witness /= np.linalg.norm(witness)
        require_close(witness @ pt @ witness, a * (a - b / 2))
        decoded = sum(np.kron(k, unit) @ opposite @ np.kron(k.T, unit) for k in trace_maps)
        swap_mean = -4 * y / (10 + 3 * y)
        s = swap(3)
        predicted = (3 - swap_mean) * np.eye(9) / 24 + (3 * swap_mean - 1) * s / 24
        require_close(decoded, weight * predicted)
        for sign, iso in [(1, sym), (-1, alt)]:
            joint = np.kron(iso, iso)
            out = joint.T @ full @ joint
            dim = iso.shape[1]
            entangled = np.eye(dim).reshape(-1) / sqrt(dim)
            prob = np.trace(out)
            require_close(prob, (1 + 2 * sign / 3 + purity) / 4)
            require_close(dim * (entangled @ out @ entangled) - prob,
                          (1 + 2 * sign / 3) * (2 * y + y**2) / 4)


def check_scalar_bounds():
    for j in range(200):
        y = Fraction(j, 100)
        fidelity = (1 + y) / 3
        a = (1 - fidelity) / 8
        b = (fidelity - a) / 3
        eta = 2 * y / (2 + y)
        assert (b - a) / (b + a) == eta
        assert (a - b / 2 >= 0) == (y <= Fraction(2, 5))
        prob = (1 - fidelity**2 - 8 * a**2) / 4
        assert -a * y / prob == -4 * y / (10 + 3 * y)
    eta = Fraction(2, 201)
    # The exact odd polynomial supplies a sharper check than sinh.
    def odd_bound(n):
        return Fraction(3, 4) * sum(comb(n, k) * (4 * eta)**k
                                    for k in range(1, n + 1, 2))
    assert odd_bound(28) < 1 < odd_bound(29)
    assert int(log(3) / (4 * float(eta))) == 27
    print("Ten density-matrix inputs, 200 exact rational inputs, and the 28-copy bound passed.")


if __name__ == "__main__":
    check_quantum_matrices()
    check_scalar_bounds()
