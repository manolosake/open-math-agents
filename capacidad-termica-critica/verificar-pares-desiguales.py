"""Check the isotropic PPT cone exactly and sample the filter identities."""
from fractions import Fraction as Rational
from itertools import combinations, product
from math import comb, gcd, lcm

TRANSPOSE_ROWS = ((1, 1), (-1, 3))
SECTORS = tuple(product(range(2), repeat=2))
TRANSPOSE = tuple(
    tuple(TRANSPOSE_ROWS[i][u] * TRANSPOSE_ROWS[j][v] for u, v in SECTORS)
    for i, j in SECTORS
)
INEQUALITIES = (
    tuple(tuple(int(i == j) for j in range(8)) for i in range(8))
    + tuple(tuple(c * t for t in row) + row for c in (3, -1) for row in TRANSPOSE)
)
TARGET_RAY = (1, 0, 0, 0, 0, 0, 0, 1)


def primitive(row):
    divisor = gcd(*row)
    return [a // divisor for a in row] if divisor > 1 else row


def ray_from_active_rows(active_rows):
    """A ray is the 1D nullspace of seven independent active constraints."""
    basis = [list(INEQUALITIES[k]) for k in active_rows]
    pivots = []
    for col in range(8):
        row = len(pivots)
        next_pivot = next((k for k in range(row, 7) if basis[k][col]), None)
        if next_pivot is None:
            continue
        basis[row], basis[next_pivot] = basis[next_pivot], basis[row]
        pivots.append(col)
        pivot = basis[row]
        for i, other in enumerate(basis):
            if i != row and other[col]:
                basis[i] = primitive(
                    [a * pivot[col] - b * other[col] for a, b in zip(other, pivot)]
                )
        if len(pivots) == 7:
            break
    if len(pivots) < 7:
        return None

    free = next(k for k in range(8) if k not in pivots)
    denominator = lcm(*(abs(row[k]) for row, k in zip(basis, pivots)))
    vector = [0] * 8
    vector[free] = denominator
    for row, k in zip(basis, pivots):
        vector[k] = -row[free] * (denominator // row[k])
    if min(vector) < 0:
        return None
    if any(sum(a * b for a, b in zip(row, vector)) < 0 for row in INEQUALITIES):
        return None
    return tuple(primitive(vector))


def binomial(degree, term):
    return comb(degree, term) if 0 <= term <= degree else 0


def comparison_polynomial(ray):
    """Coefficients of r*s*p_B - p_A with r=1+u and s=1+v."""
    coefficients = {}
    for i, j in product(range(3), repeat=2):
        coefficients[i, j] = sum(
            b * binomial(2 - e, i) * binomial(2 - f, j)
            - a * binomial(1 - e, i) * binomial(1 - f, j)
            for (e, f), a, b in zip(SECTORS, ray[:4], ray[4:])
        )
    return coefficients


def check_ppt_rays():
    vertices = {
        ray for rows in combinations(range(len(INEQUALITIES)), 7)
        if (ray := ray_from_active_rows(rows)) is not None
    }
    assert len(vertices) == 24
    equality_rays = set()
    for ray in vertices:
        coefficients = comparison_polynomial(ray)
        assert min(coefficients.values()) >= 0, ray
        if max(coefficients.values()) == 0:
            equality_rays.add(ray)
    assert equality_rays == {TARGET_RAY}
    a, b = TARGET_RAY[:4], TARGET_RAY[4:]
    max_effect = max(
        sum(t * (ai + bi) for t, ai, bi in zip(row, a, b))
        for row in TRANSPOSE
    )
    assert max_effect == 10
    coefficient = Rational(4, max_effect)
    for x, y in product(map(Rational, ("0.001", "0.01", "0.2", "0.95")), repeat=2):
        weights = [
            (1 + (-1) ** e * x) * (1 + (-1) ** f * y) / 4 for e, f in SECTORS
        ]
        success = coefficient * sum(w * (ai + bi) for w, ai, bi in zip(weights, a, b))
        fidelity = coefficient * sum(w * ai for w, ai in zip(weights, a)) / success
        assert success == (1 + x * y) / 5
        assert 2 * fidelity - 1 == (x + y) / (1 + x * y)
    print("24 rayos PPT: desigualdad exacta, rayo de igualdad único, éxito máximo exacto.")


def check_filter_identities():
    """Check Haar moments, the single-pair sign and the mixed-difference bound."""
    import numpy as np

    rng = np.random.default_rng(92067)
    identity = np.eye(2)
    paulis = (
        identity,
        np.array([[0, 1], [1, 0]]),
        np.array([[0, -1j], [1j, 0]]),
        np.diag([1, -1]),
    )
    bell = np.eye(2).ravel() / np.sqrt(2)
    vectors = [np.kron(identity, u) @ bell for u in paulis]
    phi, *errors = [np.outer(v, v.conj()) for v in vectors]
    witness = 2 * phi - np.eye(4)
    haar_sample = np.concatenate([
        np.linalg.eigh(pauli)[1].T for pauli in paulis[1:]
    ])
    haar_projectors = [np.kron(v.conj(), v) for v in haar_sample]
    twirl = sum(np.outer(w, w.conj()) for w in haar_projectors) / 6
    assert np.allclose(twirl, (np.eye(4) + 2 * phi) / 6)
    order = np.arange(16).reshape(2, 2, 2, 2).transpose(0, 2, 1, 3).ravel()

    def random_array(rows, cols):
        values = rng.normal(size=(rows, cols)) + 1j * rng.normal(size=(rows, cols))
        return values / np.linalg.norm(values)

    def signed_value(a, b, data, w):
        filt = np.kron(a.conj(), b)
        return float(np.trace(w @ filt @ data @ filt.conj().T).real)

    for _ in range(250):
        x = rng.uniform(0.0, 0.5)
        z = rng.dirichlet([1, 1, 1])
        sigma = (phi + sum(p * e for p, e in zip(z, errors))) / 2
        rho = x * phi + (1 - x) * sigma
        a, b = random_array(2, 4), random_array(2, 4)
        filtered_trace = 0.0
        det_average = 0.0
        border_witness = 0.0
        product_defect = 0.0
        auxiliary = np.kron(rho, twirl)[np.ix_(order, order)]
        matrix = random_array(4, 4)
        tau = matrix @ matrix.conj().T
        perturbed = np.kron(rho, tau)[np.ix_(order, order)]

        for v in haar_sample:
            av = a @ np.kron(identity, v[:, None])
            bv = b @ np.kron(identity, v[:, None])
            probability = signed_value(av, bv, rho, np.eye(4))
            det = abs(np.linalg.det(av) * np.linalg.det(bv))
            assert probability >= det - 1e-12
            filtered_trace += probability / 6
            det_average += det / 6
            border_witness += signed_value(av, bv, sigma, witness) / 6
            product_defect += signed_value(av, bv, rho, witness - x * np.eye(4)) / 6

        h = witness - x * np.eye(4)
        j0 = signed_value(a, b, auxiliary, h)
        assert abs(j0 - product_defect) < 1e-12
        assert j0 <= x * (det_average - filtered_trace) + (1 - x) * border_witness + 1e-12

        u, _ = np.linalg.qr(random_array(2, 2))
        a0 = np.kron(u, random_array(1, 2)) / np.sqrt(2)
        b0 = np.kron(u, random_array(1, 2)) / np.sqrt(2)
        j00 = signed_value(a0, b0, perturbed, h)
        j01 = signed_value(a0, b, perturbed, h)
        j10 = signed_value(a, b0, perturbed, h)
        j11 = signed_value(a, b, perturbed, h)
        assert abs(j00) < 1e-12 and max(j10, j01) <= 1e-12
        assert abs(j11 - j10 - j01 + j00) <= (
            8 * np.linalg.norm(a - a0) * np.linalg.norm(b - b0) + 1e-12
        )

    print("250 filtros complejos: déficit, contracciones y diferencia mixta.")


if __name__ == "__main__":
    check_ppt_rays()
    check_filter_identities()
