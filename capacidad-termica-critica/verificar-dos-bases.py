"""Contrastes numéricos de la nota, usando sólo NumPy y la biblioteca estándar."""
from functools import lru_cache
from math import asinh, pi, sin, sinh, sqrt
import numpy as np
from numpy.polynomial.hermite import hermgauss
from numpy.polynomial.legendre import leggauss


def grid(size):
    return np.arange(-(size // 2), size // 2 + 1), sqrt(2 * pi / size)


def fourier(indices):
    size = len(indices)
    return np.exp(-2j * pi * np.outer(indices, indices) / size) / sqrt(size)


def matrix(size, noise):
    indices, step = grid(size)
    delta = indices[:, None] - indices
    gram = np.exp(-noise * (step * delta) ** 2 / 2)
    phase = np.exp(-1j * step**2 * np.outer(indices, indices)).ravel()
    return np.kron(gram, gram) * np.outer(phase, phase.conj()) / size**2


def check_matrix():
    count = 0
    fold_count = 0
    nodes, weights = hermgauss(64)
    for size in (3, 5, 7):
        indices, step = grid(size)
        basis = fourier(indices)
        pure = np.eye(size).ravel() / sqrt(size)
        for noise in (.42, .87, 1.0):
            diag = np.exp(1j * sqrt(2 * noise) * nodes[:, None]
                          * step * indices)
            after_phase = np.zeros((size**2, size**2), complex)
            for phases, weight in zip(diag, weights / sqrt(pi)):
                v = (pure.reshape(size, size) * phases).ravel()
                after_phase += weight * np.outer(v, v.conj())
            reconstructed = np.zeros_like(after_phase)
            for phases, weight in zip(diag, weights / sqrt(pi)):
                # Acción sobre Bob, seguida del cambio a la base de momento.
                joint = np.kron(np.eye(size), np.diag(phases.conj()) @ basis)
                reconstructed += weight * joint @ after_phase @ joint.conj().T
            target = matrix(size, noise)
            assert np.max(np.abs(reconstructed - target)) < 2e-13
            assert np.min(np.linalg.eigvalsh(target)) >= -1e-13
            partial = target.reshape((size,) * 4).transpose(0, 3, 2, 1).reshape(target.shape)
            if noise == 1:
                pts = step * (indices[:, None] - 1j * indices).ravel()
                coherent = np.exp(-np.abs(pts[:, None] - pts)**2 / 2
                                  + 1j * np.imag(pts.conj()[:, None] * pts))
                assert np.max(np.abs(size**2 * partial - coherent)) < 2e-14
            count += 1
        for shift in range(-2 * size, 2 * size + 1):
            for theta in (.103, 1.937, 4.826):
                k = (indices + shift + size // 2) % size - size // 2
                quotient = (indices + shift - k) // size
                phases = np.exp(1j * theta * quotient) * np.exp(1j * theta * k / size)
                phases *= np.exp(-1j * theta * indices / size)
                assert np.max(np.abs(phases - np.exp(1j * theta * shift / size))) < 5e-15
                fold_count += 1
    print(f"{count} matrices por cuadratura independiente, {fold_count} plegados de índice.")


def check_rectangles():
    count = 0
    for size in (3, 5, 7, 11):
        indices, step = grid(size)
        critical = asinh(sin(pi / size)) / (pi / size)
        for noise in (.45, .83, critical - .0001, critical + .0001, 1.0):
            target = matrix(size, noise)
            some_negative = False
            for left in range(1, size):
                for right in range(1, size):
                    ix = [0, right, size * left, size * left + right]
                    cut = size**2 / 4 * target[np.ix_(ix, ix)]
                    pt = cut.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4)
                    minimum = np.linalg.eigvalsh(pt)[0]
                    gap = (sin(step**2 * left * right / 2)**2
                           - sinh(noise * (step * left)**2 / 2)
                           * sinh(noise * (step * right)**2 / 2))
                    assert (minimum < -1e-12) == (gap > 1e-11), (size, left, right)
                    some_negative |= minimum < -1e-12
                    count += 1
            assert some_negative == (noise < critical)
    print(f"{count} rectángulos por transposición parcial de cuatro por cuatro.")


def check_multiple_sites():
    rng = np.random.default_rng(728361)
    comparisons = 0
    interpolation = 0
    for n in (1, 2, 4, 7):
        for size in (3, 5, 9):
            _, step = grid(size)
            crit = asinh(sin(pi / size)) / (pi / size)
            for _ in range(15):
                u = rng.integers(-1, 2, n)
                v = rng.integers(-1, 2, n)
                if not np.any(u):
                    u[0] = 1
                if not np.any(v):
                    v[-1] = 1
                a = step * np.stack([np.zeros(n), u])
                b = step * np.stack([np.zeros(n), v])
                coords = (a[:, None, :] - 1j * b[None, :, :]).reshape(4, n)
                distance = np.sum(np.abs(coords[:, None] - coords)**2, axis=2)
                phase = np.imag(coords.conj() @ coords.T)
                for noise in (.43, .89, crit + .0001, 1.0):
                    pt = np.exp(-.5 * noise * distance + 1j * phase) / 4
                    prediction = (sin(float(np.dot(a[1], b[1])) / 2)**2
                                  > sinh(noise * float(np.sum(a[1]**2)) / 2)
                                  * sinh(noise * float(np.sum(b[1]**2)) / 2) + 1e-12)
                    assert (np.linalg.eigvalsh(pt)[0] < -1e-12) == prediction
                    if noise > crit:
                        assert not prediction
                    comparisons += 1
                for i in range(len(coords)):
                    shifted = coords - coords[i]
                    factors = np.delete(shifted, i, axis=0)
                    vals = np.prod(1 - shifted @ factors.conj().T
                                   / np.sum(np.abs(factors)**2, axis=1), axis=1)
                    assert np.allclose(vals, np.eye(4)[i])
                    interpolation += 1
    print(f"{comparisons} rectángulos de palabras y {interpolation} polinomios cardinales.")


@lru_cache(maxsize=32)
def decoder(size, noise):
    indices, step = grid(size)
    length = size * step
    nodes, weights = leggauss(224)
    points, weights = length / 2 * nodes, length / 2 * weights
    gamma = (1.25 + noise) ** .25
    hermite0 = np.sqrt(gamma) / pi**.25 * np.exp(-.5 * (gamma * points)**2)
    hermite = np.stack([hermite0, sqrt(2) * gamma * points * hermite0])
    plane = np.exp(1j * np.outer(points, step * indices)) / sqrt(length)
    rows = (hermite * weights) @ plane @ fourier(indices)
    assert np.max(np.linalg.eigvalsh(rows @ rows.conj().T)) <= 1 + 1e-11
    return rows


def envelope_pair(size, noise, center_a, center_b):
    indices, step = grid(size)
    gram = np.exp(-noise * step**2 / 2 * (indices[:, None] - indices)**2)
    rows = decoder(size, noise)
    a, b = indices - center_a, indices - center_b
    wa = np.exp(-.25 * (step * a)**2)
    wb = np.exp(-.25 * (step * b)**2)
    wa /= np.linalg.norm(wa)
    wb /= np.linalg.norm(wb)
    shared = np.exp(-1j * step**2 * np.outer(a, b)) * np.outer(wa, wb)
    la = rows[:, (a + size // 2) % size]
    lb = rows[:, (b + size // 2) % size] * np.array([1, 1j])[:, None]
    amps = [np.outer(i, j) * shared for i in la for j in lb]
    convolved = np.stack([(gram @ v @ gram).ravel() for v in amps])
    filtered = convolved @ np.stack([v.ravel() for v in amps]).conj().T
    assert np.max(np.abs(filtered - filtered.conj().T)) < 1e-11
    probability = np.trace(filtered).real
    advantage = (2 * filtered[0, 3] - filtered[1, 1] - filtered[2, 2]).real
    return probability, advantage, filtered


def gaussian_reference(noise):
    nbar = sqrt(1.25 + noise) - .5
    denom = (1 + nbar)**2 - 1
    h = (nbar * (1 + nbar) - 1) / denom
    j = 1 / denom
    block = np.diag([1, h, h, h*h + j*j]) / denom
    block[0, 3] = block[3, 0] = j / denom
    return block


def check_filters():
    for noise in (.88, .985, 1 - 2**-10, 1.0):
        ideal = gaussian_reference(noise)
        prob = np.trace(ideal)
        weight = 2 * ideal[0, 3] - ideal[1, 1] - ideal[2, 2]
        nbar = sqrt(1.25 + noise) - .5
        assert abs(weight - 2 * (1-noise) / ((1 + nbar)**2 - 1)**2) < 4e-16
        for size in (31, 63, 127):
            for ca, cb in ((0, 0), (size // 4, -size // 4)):
                p, w, filtered = envelope_pair(size, noise, ca, cb)
                if size == 127:
                    assert np.max(np.abs(filtered - ideal)) < 2e-8, (size, noise, ca, cb)
                if noise == 1 - 2**-10 and ca == 0:
                    threshold = 1 - asinh(sin(pi / size)) / (pi / size)
                    print(f"M={size:3d} centros 0,0   P={p:.10f} W={w:.10f}"
                          f" F={(1 + w / p) / 2:.10f} margen para rectángulo={threshold:.8f}")
        print(f"t={noise:.9f}, predicción gaussiana P={prob:.10f} W={weight:.10f}")
    crit = gaussian_reference(1)
    bell = np.array([(crit[0, 0]+crit[3, 3])/2 + crit[0, 3],
                     (crit[0, 0]+crit[3, 3])/2 - crit[0, 3], crit[1, 1], crit[2, 2]])
    assert np.allclose(bell / np.trace(crit), [1/2, 5/34, 3/17, 3/17])


if __name__ == "__main__":
    check_matrix()
    check_rectangles()
    check_multiple_sites()
    check_filters()

