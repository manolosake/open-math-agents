from fractions import Fraction
from math import comb, factorial, prod


def falling(number, count):
    return prod(number - index for index in range(count))


def rising(number, count):
    return prod(number + index for index in range(count))


def choose(number, count):
    return comb(number, count) if 0 <= count <= number else 0


def inverse_coefficients(d, m, r, extra, u):
    a = d + m + r - 1
    return [
        u**i / (factorial(i) * falling(a, i))
        * sum(
            Fraction(comb(m-i, j) * rising(extra, j), falling(a-i, j))
            * (-u)**j
            for j in range(m-i + 1)
        )
        for i in range(m + 1)
    ]


def gamma_moments(shape, extra, u, degree):
    moments = [Fraction(1)]
    for n in range(1, degree + 1):
        moments.append(
            sum(
                comb(n-1, j-1) * factorial(j-1)
                * (shape + extra * (-u)**j) * moments[n-j]
                for j in range(1, n + 1)
            )
        )
    return moments


def sector_spectrum(d, m, r):
    a = d + m + r - 1

    def dimension(t):
        return comb(d+t-1, t) if t >= 0 else 0

    for h in range(m + 1):
        multiplicity = (
            dimension(m-h) * dimension(r-h)
            - dimension(m-h-1) * dimension(r-h-1)
        )
        eigenvalue = Fraction(
            factorial(m) * factorial(r) * factorial(d-1),
            factorial(h) * factorial(a-h),
        )
        yield h, multiplicity * eigenvalue


def check_extensions():
    cases = 0
    for d in range(2, 7):
        for r in range(1, 6):
            for m in range(1, r + 1):
                a = d + m + r - 1
                spectrum = list(sector_spectrum(d, m, r))
                assert sum(weight for _, weight in spectrum) == 1
                for u in map(Fraction, ["0", "1/9", "1/2", "7/8", "1"]):
                    target = [
                        u**j / (factorial(j) * falling(a, j))
                        for j in range(m + 1)
                    ]
                    weights = [
                        coeff * falling(m, j) * falling(r, j)
                        for j, coeff in enumerate(target)
                    ]
                    normalizer = sum(weights)
                    mean = sum(j * w for j, w in enumerate(weights)) / normalizer
                    assert u*m*r / (a + u*(m+r)) <= mean <= u*m*r / a
                    for j in range(m + 1):
                        shifted = dict(sector_spectrum(d, m-j, r-j))
                        measured = [
                            weight * falling(h, j) * falling(a-h, j)
                            / (falling(m, j) * falling(r, j))
                            for h, weight in spectrum
                        ]
                        assert measured == [shifted.get(h-j, 0) for h in range(m+1)]
                        assert sum(
                            h*(a-h)*weight
                            for h, weight in enumerate(measured)
                        ) == m*r+j*(d-1)
                    for extra in range(18):
                        coeffs = inverse_coefficients(d, m, r, extra, u)
                        moments = gamma_moments(d+r, extra, u, m)
                        for i, coeff in enumerate(coeffs):
                            expected = (
                                u**i * factorial(d+r-1) * moments[m-i]
                                / (factorial(i) * factorial(d+m+r-1))
                            )
                            assert coeff == expected
                        if extra*u <= d+r:
                            assert all(coeff >= 0 for coeff in coeffs)
                        elif u > 0:
                            assert coeffs[m-1] < 0
                        recovered = coeffs
                        for _ in range(extra):
                            recovered = [
                                coeff + (j+1)*(m-j)*recovered[j+1]
                                if j < m else coeff
                                for j, coeff in enumerate(recovered)
                            ]
                        assert recovered == target
                        extended_spectrum = sector_spectrum(d, m, r+extra)
                        extended_a = a+extra
                        extended_trace = sum(
                            weight * sum(
                                coeff * falling(h, j) * falling(extended_a-h, j)
                                for j, coeff in enumerate(coeffs)
                            )
                            for h, weight in extended_spectrum
                        )
                        assert extended_trace == normalizer
                        cases += 1
    return cases


def check_counts():
    cases = 0
    for total in range(1, 25):
        for real in range(1, total + 1):
            assert Fraction(1, total // real) <= Fraction(2*real, total)
            for keep in range(total + 1):
                weights = [
                    Fraction(
                        choose(real, j) * choose(total-real, keep-j),
                        comb(total, keep),
                    )
                    for j in range(keep + 1)
                ]
                assert sum(weights) == 1
                assert sum(j * w for j, w in enumerate(weights)) == Fraction(
                    real*keep, total
                )
                for remove in range(real + 1):
                    if total > remove:
                        assert Fraction(real-remove, total-remove) <= Fraction(
                            real, total
                        )
                cases += 1
    return cases


def check_mode_assignments():
    cases = 0
    for n0 in range(5):
        for n1 in range(4):
            for n2 in range(5):
                n3 = 2
                inside, outside = n0 + n1, n2 + n3
                total = inside + outside
                for k0 in range(n0 + 1):
                    for k1 in range(n1 + 1):
                        for k2 in range(n2 + 1):
                            for k3 in range(n3 + 1):
                                retained, discarded = k0 + k1, k2 + k3
                                real = retained + discarded
                                joint = Fraction(
                                    comb(n0, k0) * comb(n1, k1)
                                    * comb(n2, k2) * comb(n3, k3),
                                    comb(total, real),
                                )
                                split = (
                                    Fraction(
                                        comb(inside, retained)
                                        * comb(outside, discarded),
                                        comb(total, real),
                                    )
                                    * Fraction(
                                        comb(n0, k0) * comb(n1, k1),
                                        comb(inside, retained),
                                    )
                                    * Fraction(
                                        comb(n2, k2) * comb(n3, k3),
                                        comb(outside, discarded),
                                    )
                                )
                                assert joint == split
                                cases += 1
    return cases


if __name__ == "__main__":
    print(f"Extensiones y espectros verificados: {check_extensions()}")
    print(f"Leyes hipergeométricas verificadas: {check_counts()}")
    print(f"Asignaciones por modo verificadas: {check_mode_assignments()}")
