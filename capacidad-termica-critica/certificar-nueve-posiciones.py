"""Certificado racional del filtro de nueve posiciones para M=31 y t=1023/1024."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial

SIZE = 31
NOISE = Q(1023, 1024)
PI_APPROX = Q(3141592653589793, 10**15)
PRECISION = 10**15
KERNEL_ERROR = Q(1, 10**12)
SCALARS = (10000, 8165, 4445, 1614, 390)


def arctangent_bounds(inverse):
    x = Q(1, inverse)
    truncated = sum((-1)**j * x**(2*j + 1) / (2*j + 1) for j in range(22))
    return truncated, truncated + x**45 / 45


def verify_precision():
    a0, a1 = arctangent_bounds(5)
    b0, b1 = arctangent_bounds(239)
    lower, upper = 16 * a0 - 4 * b1, 16 * a1 - 4 * b0
    assert PI_APPROX - Q(1, 10**15) < lower <= upper < PI_APPROX + Q(1, 10**15)
    assert Q(14**97, factorial(97)) < Q(1, 10**24)


def scaled_taylor(kind, x):
    assert abs(x) < 14
    term = Q(1)
    acc = Q(0)
    for r in range(97):
        if kind == "exp":
            assert x <= 0
            acc += term
        elif kind == "sin":
            acc += (0, 1, 0, -1)[r % 4] * term
        else:
            assert kind == "cos"
            acc += (1, 0, -1, 0)[r % 4] * term
        term = term * x / (r + 1)
    return (PRECISION * acc).__floor__()


@lru_cache(maxsize=None)
def exp_value(u):
    assert 0 <= u <= 128
    return scaled_taylor("exp", -PI_APPROX * NOISE * u / SIZE)


@lru_cache(maxsize=None)
def trig_value(kind, v):
    assert abs(v) <= 32
    return scaled_taylor(kind, 2 * PI_APPROX * v / SIZE)


def enclose(coefficients, denominator):
    estimate = 0
    mass = 0
    for (kind, u, v), weight in coefficients.items():
        estimate += weight * exp_value(u) * trig_value(kind, v)
        mass += abs(weight)
    center = Q(estimate, denominator * PRECISION**2)
    # Both factors have derivative of absolute value <= 1 on the real interval.
    # Changing pi, Taylor truncation, and scaling together cost < 10^-12 per product.
    radius = KERNEL_ERROR * mass / denominator
    return center - radius, center + radius


def certify():
    verify_precision()
    ix = range(-4, 5)
    n0 = sum(SCALARS[abs(i)]**2 for i in ix)
    n1 = sum((i * SCALARS[abs(i)])**2 for i in ix)
    pcoef, wcoef = defaultdict(int), defaultdict(int)
    for a, k, b, l in product(ix, repeat=4):
        weight = SCALARS[abs(a)] * SCALARS[abs(k)] * SCALARS[abs(b)] * SCALARS[abs(l)]
        u, v = (a-b)**2 + (k-l)**2, a*k-b*l
        pcoef["cos", u, v] += weight * (n1 + a*b*n0) * (n1 + k*l*n0)
        wcoef["sin", u, v] -= weight * 2*b*l
        wcoef["cos", u, v] -= weight * (a*b + k*l)
    pmin, pmax = enclose(pcoef, SIZE**2 * n0**2 * n1**2)
    wmin, wmax = enclose(wcoef, SIZE**2 * n0 * n1)
    assert Q(3250, 100000) < pmin <= pmax < Q(3251, 100000)
    assert Q(11210, 10**9) < wmin <= wmax < Q(11211, 10**9)
    fmin, fmax = (1 + wmin / pmax) / 2, (1 + wmax / pmin) / 2
    assert Q(50017, 100000) < fmin <= fmax < Q(50018, 100000)
    print("Intervalos certificados con fracciones:")
    print("0.03250 < P < 0.03251")
    print("0.000011210 < W < 0.000011211")
    print("0.50017 < F < 0.50018")


if __name__ == "__main__":
    certify()

