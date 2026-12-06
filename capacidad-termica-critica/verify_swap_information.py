"""Verify symmetry-sector probabilities and matched-plane formulas for two qutrits.

The density matrices use NumPy. The boundary coefficients use exact fractions.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import sqrt

import numpy as np

from verify_opposite_swap_outcomes import paired_copies, require_close, symmetric_bases


def adjoint_projector(sym):
    unit = np.eye(3, dtype=complex)
    generators = [np.diag([1, -1, 0]) / sqrt(2), np.diag([1, 1, -2]) / sqrt(6)]
    for i, j in combinations(range(3), 2):
        matrix = np.outer(unit[i], unit[j])
        generators.extend([(matrix + matrix.T) / sqrt(2),
                           1j * (matrix - matrix.T) / sqrt(2)])
    columns = []
    for h in generators:
        lifted = sym.T @ (np.kron(h, unit) + np.kron(unit, h)) @ sym
        columns.append(lifted.reshape(-1) / sqrt(5))
    vectors = np.column_stack(columns)
    require_close(vectors.conj().T @ vectors, np.eye(8))
    return vectors @ vectors.conj().T


def check_planes(full, a, b, basis):
    k = basis.shape[1]
    p = basis @ basis.conj().T
    tensor = p.reshape((3,) * 4)
    partials = [np.trace(tensor, axis1=i, axis2=i + 2) for i in (0, 1)]
    embed = np.kron(basis, basis.conj())
    block = embed.conj().T @ full @ embed
    probability = np.trace(block)
    expected = a**2 * k**2 + a*b * sum(np.trace(z @ z) for z in partials) + b**2 * k
    require_close(probability, expected)
    bell = np.eye(k).reshape(-1) / sqrt(k)
    require_close(k * (bell @ block @ bell) - probability, k * (k - 1) * (b**2 - a**2))
    return probability


def check_matrices():
    sym, alt = symmetric_bases()
    sym_sym, sym_alt, alt_alt = (np.kron(sym, sym), np.kron(sym, alt), np.kron(alt, alt))
    phi3 = np.eye(3).reshape(-1) / sqrt(3)
    phi6 = np.eye(6).reshape(-1) / sqrt(6)
    bell6 = np.outer(phi6, phi6)
    adj = adjoint_projector(sym)
    remaining = np.eye(36) - adj - bell6
    require_close(np.trace(remaining), 27)

    triple = np.eye(27).reshape((3,) * 6)
    p = np.kron(sym, np.eye(3))
    sector = p.T @ ((np.eye(27) + triple.swapaxes(0, 2).reshape(27, 27)
                     + triple.swapaxes(1, 2).reshape(27, 27)) / 3) @ p
    require_close(sector @ sector, sector)
    require_close(np.trace(sector), 10)

    # Two aligned Alice--Bob products realizing the two separable endpoints.
    for v, expected in [(np.eye(9)[0], 8/15), (sym[:, 1], 2/15)]:
        v = sym.T @ v
        product = np.kron(v, v.conj())
        require_close(product @ adj @ product, expected)
        require_close(product @ bell6 @ product, 1/6)

    omega = np.exp(2j * np.pi / 3)
    fourier = np.column_stack([np.diag([omega**(h*j) for j in range(3)]).reshape(-1)
                               for h in (0, 1)]) / sqrt(3)
    rng = np.random.default_rng(59311)
    trial, _ = np.linalg.qr(rng.normal(size=(9, 3)) + 1j * rng.normal(size=(9, 3)))
    for y in (0., .0001, .01, .17, .39, .4, .401, .7, 1.2, 1.95):
        a, b = (2-y)/24, (2+3*y)/24
        rho = a * np.eye(9) + 3 * b * np.outer(phi3, phi3)
        full = paired_copies(rho)
        pp = sym_sym.T @ full @ sym_sym
        eigen1, eigen8 = a*a + 4*a*b + 6*b*b, a*a + 2.5*a*b
        require_close(pp, eigen1*bell6 + eigen8*adj + a*a*remaining)
        pp_probability = np.trace(pp)
        face8 = (5/6) * 8 * eigen8 / (8 * eigen8 + 27*a*a)
        if y <= .4:
            weight = (face8 - 2/15) / (8/15 - 2/15)
            assert -1e-13 <= weight <= 1 + 1e-13
        else:
            assert face8 > 8/15
        require_close(eigen1 / pp_probability,
                      (1 + (5/3) * (2*y + y*y) / (4*pp_probability)) / 6)
        mm = alt_alt.T @ full @ alt_alt
        mm_probability = np.trace(mm)
        mm_f = phi3 @ mm @ phi3
        require_close(mm, mm_f * np.outer(phi3, phi3) +
                      (mm_probability - mm_f) * (np.eye(9) - np.outer(phi3, phi3)) / 8)
        pm = sym_alt.T @ full @ sym_alt
        prob = np.trace(pm)
        f = -4*y / (10 + 3*y)
        symmetric_weight = (1 + 2*f) / 3
        require_close(pm / prob, symmetric_weight * sector / 10
                      + (1-symmetric_weight) * (np.eye(18)-sector) / 8)
        require_close(pp_probability + mm_probability + 2*prob, 1)
        qplus = check_planes(full, a, b, fourier)
        qminus = check_planes(full, a, b, alt[:, :2])
        check_planes(full, a, b, trial[:, :2])
        check_planes(full, a, b, trial)
        if y == 0:
            require_close(3*qplus, 13/72)
            require_close(1.5*qminus, 3/32)


def check_coefficients():
    equal_plus = Q(11, 24) * Q(20, 11)**2 / 10
    equal_minus = Q(1, 8) * Q(4, 3)**2 / 4
    opposite = (Q(2, 3) * Q(-2, 5))**2 / (2*Q(1, 3)*Q(2, 3))
    traced = (Q(1, 2)*Q(-2, 5))**2 / (2*Q(1, 2)**2)
    assert opposite == 2*traced == Q(4, 25)
    total = equal_plus + equal_minus + Q(5, 12)*opposite
    assert total == Q(271, 990) and 2*total == Q(271, 495)
    assert Q(1, 18) / Q(13, 216) == Q(12, 13)
    assert Q(1, 18) / Q(1, 16) == Q(8, 9)
    qubits = (Q(13, 72)*Q(12, 13)**2 + Q(3, 32)*Q(8, 9)**2) / 2
    assert qubits == Q(40, 351)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_matrices()
    check_coefficients()
    print("Ten four-qutrit density matrices, four matched planes per input, and all rational coefficients passed.")
