"""Exact checks for the scalar identities in the reliability note."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial


def optical_moments():
    for real, imag in product((Q(-1, 3), Q(-1, 20), Q(0), Q(1, 12)), repeat=2):
        distance = (1 - real) ** 2 + imag ** 2
        cross = real * (1 - real) - imag ** 2
        inverse_second_moment = distance * (1 + 2 * cross / distance)
        assert inverse_second_moment == 1 - real ** 2 - imag ** 2

    for delta, s, order in product(
        (Q(1, 100), Q(1, 32), Q(1, 16)),
        (Q(-1), Q(-1, 4), Q(0)),
        (2, 3, 4),
    ):
        real_noise = 1 - delta
        reference_noise = 1 - s * delta
        h = 1 - real_noise / reference_noise
        assert 0 <= order * h <= Q(1, 2)
        inverse_scale = Q(1) / real_noise - order * (
            Q(1) / real_noise - Q(1) / reference_noise
        )
        integral = (real_noise / reference_noise) ** order / (real_noise * inverse_scale)
        assert integral == (1 - h) ** order / (1 - order * h)
    print("Momentos ópticos: 16 instancias complejas y 27 reales exactas.")


def lagrange_extrapolation():
    for k in range(1, 22):
        nodes = [Q(-j, k) for j in range(k + 1)]
        weights = []
        for node in nodes:
            weight = Q(1)
            for other in nodes:
                if other != node:
                    weight *= (1 - other) / (node - other)
            weights.append(weight)
        for degree in range(k + 1):
            assert sum(w * x ** degree for w, x in zip(weights, nodes)) == 1
        assert sum(abs(w) for w in weights) <= Q((4 * k) ** k, factorial(k))
    print("Extrapolación: monomios y cota de Lagrange hasta grado 21.")


def check_parity_pool():
    for t, zeta in product(
        (Q(1, 1000), Q(1, 160), Q(1, 48), Q(1, 18)),
        (Q(0), Q(1, 128), Q(1, 48), Q(1, 32)),
    ):
        a = (1 + t) / 2
        c = d = zeta * t / 2
        b = 1 - a - c - d
        good, bad = a + c, b + d
        h_good, h_bad = c / good, d / bad
        growth = 1
        while growth * t < Q(1, 8):
            success = (a + c) ** 2 + (b + d) ** 2
            assert success >= Q(1, 2)
            contrast, phase_error = 2 * a - 1, c
            a, b, c, d = (
                (a * a + c * c) / success,
                (b * b + d * d) / success,
                2 * a * c / success,
                2 * b * d / success,
            )
            growth *= 2
            norm = good ** growth + bad ** growth
            closed_c = (1 - (1 - 2 * h_good) ** growth) * good ** growth / (2 * norm)
            closed_d = (1 - (1 - 2 * h_bad) ** growth) * bad ** growth / (2 * norm)
            assert (c, d) == (closed_c, closed_d)
            assert a + c == good ** growth / norm
            assert 2 * a - 1 == contrast * (1 - 2 * phase_error) / success
        assert 2 * a - 1 >= Q(1, 32)
        assert c + d <= zeta / 2
    print("Comparaciones de pares: 16 trayectorias exactas frente a la fórmula de paridad.")


def next_population(counts):
    next_counts = [Q(0)] * ((len(counts) - 1) // 2 + 1)
    for initial, mass in enumerate(counts):
        if not mass:
            continue
        pairs = initial // 2
        for k in range(pairs + 1):
            next_counts[k] += mass * Q(comb(pairs, k), 2 ** pairs)
    return next_counts


def check_population():
    for m in (1, 2, 7, 8, 9, 31, 32, 33, 65, 127, 128, 129):
        counts = [Q(0)] * m + [Q(1)]
        for k in range(5):
            s = Q(m, 4 ** k)
            assert sum(counts) == 1
            mean = sum(j * w for j, w in enumerate(counts))
            second = sum(j * j * w for j, w in enumerate(counts))
            assert s - Q(1, 3) <= mean <= s
            assert second <= s * s + 2 * s / 3
            if s >= 2:
                assert 1 - counts[0] >= (s - Q(1, 3)) ** 2 / (s * s + 2 * s / 3)
                assert counts[0] <= Q(1, 2)
            counts = next_population(counts)
    print("Inventario aleatorio: leyes binomiales exactas y cotas de supervivencia.")


if __name__ == "__main__":
    optical_moments()
    lagrange_extrapolation()
    check_parity_pool()
    check_population()
