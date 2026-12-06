"""Comprueba identidades finitas de la nota y estima sus momentos gaussianos."""

from fractions import Fraction as Q
from math import ceil, comb, erfc, exp, pi, sqrt


def binomial_weights(n, p):
    return [comb(n, k) * p**k * (1 - p)**(n - k) for k in range(n + 1)]


def binomial_tail(n, p, cutoff):
    if cutoff > n:
        return Q(0)
    return sum(binomial_weights(n, p)[max(0, cutoff):])


def check_flag():
    for m in (4, 5, 7, 8, 11):
        n = m * m
        p = Q(1, m)
        cutoff = ceil(Q(n, 3) - m)
        common = Q(7, 2)
        effect = [
            common * binomial_tail(d, 1 - 2 * p, cutoff)
            + (1 + p)**(n - d) * (1 - 2 * p)**d * (d >= cutoff)
            for d in range(n + 1)
        ]
        for k in range(n + 1):
            direct = sum(
                prob * value
                for prob, value in zip(binomial_weights(k, Q(2, 3)), effect)
            )
            closed = (
                common * binomial_tail(k, Q(2, 3) * (1 - 2 * p), cutoff)
                + (1 + p)**(n - k) * (1 - p)**k
                * binomial_tail(k, Q(2, 3) * (1 - 2 * p) / (1 - p), cutoff)
            )
            assert direct == closed
            assert 0 <= closed <= 24
    print("Efecto binario por palabra, identidades racionales correctas.")


def radial_walsh(n, weights, mask_size):
    coefficient = Q(0)
    for k, value in enumerate(weights):
        smallest_overlap = max(0, k - (n - mask_size))
        largest_overlap = min(k, mask_size)
        multiplicity = sum(
            (-1)**j * comb(mask_size, j) * comb(n - mask_size, k - j)
            for j in range(smallest_overlap, largest_overlap + 1)
        )
        coefficient += value * multiplicity
    return coefficient / 2**n


def check_probe():
    for m in (4, 5, 6, 8):
        n = m * m
        width = Q(2)
        window = [
            max(Q(0), min(Q(1), width + 1 - abs((Q(k) - Q(n, 2)) / m)))
            for k in range(n + 1)
        ]
        walsh = [radial_walsh(n, window, s) for s in range(n + 1)]
        parseval = sum(comb(n, s) * coeff**2 for s, coeff in enumerate(walsh))
        expected_parseval = sum(
            prob * value**2
            for prob, value in zip(binomial_weights(n, Q(1, 2)), window)
        )
        assert parseval == expected_parseval
        spectral = sum(
            s * comb(n, s) * coeff**2 for s, coeff in enumerate(walsh)
        )
        coordinate = Q(n, 4) * sum(
            prob * (window[k + 1] - window[k])**2
            for k, prob in enumerate(binomial_weights(n - 1, Q(1, 2)))
        )
        assert spectral == coordinate
        assert (spectral > 0) == (m > 2 * width)
        # Función Lipschitz con dos colas constantes y un tramo lineal central.
        a = [min(Q(1), max(Q(0), Q(k, m) - Q(m, 2))) for k in range(n + 1)]
        mean = sum(prob * value for prob, value in zip(binomial_weights(n, Q(1, 2)), a))
        centered = [value - mean for value in a]
        assert radial_walsh(n, centered, 0) == 0
        assert all(
            abs(radial_walsh(n, centered, s)) <= Q(1, 2 * m)
            for s in range(1, n + 1)
        )
    print("Parseval, energía de Walsh y cota de los coeficientes correctas.")


def check_stock():
    for probabilities in ((Q(1),), (Q(3, 5), Q(2, 5)), (Q(1, 2), Q(1, 3), Q(1, 6))):
        for dimension in (1, 2, 4, 13):
            product = [prob / dimension for prob in probabilities for _ in range(dimension)]
            for rank in range(1, 2 * len(product) + 1):
                retained = sum(product[:rank])
                retained_data = sum(probabilities[:ceil(Q(rank, dimension))])
                assert retained <= retained_data
                if rank < dimension:
                    assert retained <= Q(rank, dimension)
    print("Cotas de la masa de Schmidt con banco perfecto correctas.")


def normal_cdf(z):
    return erfc(-z / sqrt(2)) / 2


def continuous_flag(z):
    return (3.5 * normal_cdf(2 * z + 1) + exp(-2 * z - 0.5) * normal_cdf(2 * z + 2)) / 24


def gauss_integral(function, width=7, intervals=14000):
    step = 2 * width / intervals
    integral = 0.0
    for j in range(intervals + 1):
        z = -width + step * j
        density = sqrt(2 / pi) * exp(-2 * z * z)
        weight = 1 if j in (0, intervals) else 2 if j % 2 == 0 else 4
        integral += weight * density * function(z)
    return integral * step / 3


def report_moments():
    mean = gauss_integral(continuous_flag)
    variance = gauss_integral(lambda z: (continuous_flag(z) - mean)**2)
    print(f"Cuadratura ilustrativa, media={mean:.10f}, varianza={variance:.10f}.")
    print(f"Límites de conteo crítico, a(-3)={continuous_flag(-3):.8f}, a(3)={continuous_flag(3):.8f}.")


if __name__ == "__main__":
    check_flag()
    check_probe()
    check_stock()
    report_moments()
