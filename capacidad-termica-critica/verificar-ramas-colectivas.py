"""Contrastes numéricos para la cota de ramas ópticas colectivas."""
import math

import numpy as np


def unitary(rng, dimension):
    sample = rng.normal(size=(dimension, dimension))
    sample = sample + 1j * rng.normal(size=sample.shape)
    return np.linalg.qr(sample)[0]


def schatten(matrix, p):
    return np.linalg.norm(np.linalg.svd(matrix, compute_uv=False), ord=p)


def check_sector():
    rng = np.random.default_rng(20261130)
    count = 0
    for p in (1.001, 1.01, 1.05, 1.2, 1.5, 1.8, 2.0):
        theta = math.acos((2 - p) / p)
        for size in (2, 4, 9, 16):
            for repeat in range(16):
                singular = np.sort(np.exp(rng.uniform(-8, 2, size)))[::-1]
                if repeat % 2 == 0:
                    singular[size // 2 :] = 0
                left, right = unitary(rng, size), unitary(rng, size)
                matrix = (left * singular) @ right.conj().T
                points = rng.normal(size=(size, 3))
                distances = np.sum((points[:, None, :] - points) ** 2, axis=2) / 2
                generator = distances * matrix
                dual_pairing = np.dot(singular ** (p - 1),
                                      np.diag(left.conj().T @ generator @ right))
                tolerance = 2e-11 * max(1, abs(dual_pairing))
                assert dual_pairing.real >= -tolerance
                tangent = (2 - p) / (2 * math.sqrt(p - 1))
                assert abs(dual_pairing.imag) <= tangent * dual_pairing.real + tolerance
                initial = np.linalg.norm(singular, ord=p)
                length = math.exp(rng.uniform(-4, 2))
                for sign in (-1, 1):
                    time = length * np.exp(1j * sign * theta)
                    evolved = np.exp(-time * distances) * matrix
                    assert schatten(evolved, p) <= (1 + 5e-12) * initial
                count += 1
    print(f"Rango numérico y contracción en los dos rayos: {count} matrices.")


def binomial_masses(n, p):
    mode = int((n + 1) * p)
    mass = np.zeros(n + 1)
    mass[mode] = 1
    for k in range(mode, n):
        mass[k + 1] = mass[k] * ((n - k) / (k + 1)) * p / (1 - p)
    for k in range(mode, 0, -1):
        mass[k - 1] = mass[k] * (k / (n - k + 1)) * (1 - p) / p
    return mass / np.sum(mass)


def check_detection():
    gap = 0.7
    p = (1 + math.exp(-gap)) / 2
    derivative = gap * math.exp(-gap) / 2
    limit = derivative * math.sqrt(2 / (math.pi * p * (1 - p)))
    print("Pendiente del contraste dividida por la raíz de n")
    for n in (32, 128, 512, 2048, 8192, 32768):
        centered = np.arange(n + 1) - n * p
        moment = np.dot(np.abs(centered), binomial_masses(n, p))
        slope = derivative * moment / (p * (1 - p) * math.sqrt(n))
        print(f"  n={n:5d}: {slope:.9f}")
    print(f"  Límite:  {limit:.9f}")
    assert abs(slope - limit) < 1e-5


if __name__ == "__main__":
    check_sector()
    check_detection()
