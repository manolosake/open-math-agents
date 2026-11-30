"""Intervalos para el filtro de dos filas en J_{M,1-delta}, con una copia."""

from collections import Counter
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import factorial


PRECISION = 105
DOWN = Context(prec=PRECISION, rounding=ROUND_FLOOR)
UP = Context(prec=PRECISION, rounding=ROUND_CEILING)
NEAREST = Context(prec=PRECISION, rounding=ROUND_HALF_EVEN)
ZERO = Decimal(0)
ONE = Decimal(1)
PI_CENTER = Fraction(
    "3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986280348253421170679"
)
PI_RADIUS = Fraction(1, 10**100)
COS_RADIUS = Decimal("1e-105")


def fraction_bounds(value):
    numerator, denominator = Decimal(value.numerator), Decimal(value.denominator)
    return DOWN.divide(numerator, denominator), UP.divide(numerator, denominator)


def multiply(a, b):
    lo = min(DOWN.multiply(u, v) for u, v in product(a, b))
    hi = max(UP.multiply(u, v) for u, v in product(a, b))
    return lo, hi


def add(a, b):
    return DOWN.add(a[0], b[0]), UP.add(a[1], b[1])


def opposite(a):
    return a[1].copy_negate(), a[0].copy_negate()


def verify_constants():
    def arctangent_bounds(inverse, terms):
        x = Fraction(1, inverse)
        lower = sum((-1)**j * x**(2*j + 1) / (2*j + 1) for j in range(terms))
        assert terms % 2 == 0
        upper = lower + x**(2*terms + 1) / (2*terms + 1)
        return lower, upper

    a0, a1 = arctangent_bounds(5, 78)
    b0, b1 = arctangent_bounds(239, 24)
    assert PI_CENTER - PI_RADIUS < 16*a0 - 4*b1
    assert 16*a1 - 4*b0 < PI_CENTER + PI_RADIUS
    assert Fraction(4**144, factorial(144)) < Fraction(COS_RADIUS)


PI_BOUNDS = (
    fraction_bounds(PI_CENTER - PI_RADIUS)[0],
    fraction_bounds(PI_CENTER + PI_RADIUS)[1],
)


@lru_cache(maxsize=None)
def cosine(turn):
    turn %= 1
    angle = multiply(PI_BOUNDS, fraction_bounds(2*min(turn, 1-turn)))
    angle_squared = multiply(angle, angle)
    total = term = (ONE, ONE)
    for j in range(1, 72):
        reciprocal = fraction_bounds(Fraction(1, (2*j-1)*(2*j)))
        term = multiply(multiply(term, angle_squared), reciprocal)
        total = add(total, opposite(term) if j % 2 else term)
    return add(total, (COS_RADIUS.copy_negate(), COS_RADIUS))


def phase_coefficients(size):
    indices = range(-(size//2), 1+size//2)
    support = [(a, k) for a, k in product(indices, repeat=2) if k % 3 in (0, 2)]
    probability, transpose = Counter(), Counter()
    phase_modulus = 3 * size
    for (a, k), (b, ell) in product(support, repeat=2):
        squares = a*a + k*k + b*b + ell*ell
        dot = a*b + k*ell
        az = a if k % 3 == 0 else 0
        bz = b if ell % 3 == 0 else 0
        v = (3*(b*k-a*ell) + size*(bz-az)) % phase_modulus
        sign = 1 if k % 3 == ell % 3 else -1
        transpose[squares, dot, v] += sign
        if k % 3 == ell % 3:
            v = 3*(b*ell-a*k)
            probability[squares, dot, v % phase_modulus] += 1
            probability[squares, dot, (v+size*(b-a)) % phase_modulus] += 1
    return probability, transpose


def verify(size, exponent):
    delta = Fraction(1, 2**exponent)
    t = 1-delta
    cosine_table = [cosine(Fraction(v, 3*size)) for v in range(3*size)]

    @lru_cache(maxsize=None)
    def exponential(squares, dot):
        coefficient = -Fraction(squares, 3) + 2*t*dot/size
        lower, upper = multiply(PI_BOUNDS, fraction_bounds(coefficient))
        # Decimal.exp is correctly rounded to nearest. An adjacent
        # representable decimal bounds it in each direction.
        return NEAREST.next_minus(NEAREST.exp(lower)), NEAREST.next_plus(NEAREST.exp(upper))

    def sum_interval(coefficients):
        total = (ZERO, ZERO)
        for (squares, dot, phase), count in coefficients.items():
            if count:
                value = multiply(exponential(squares, dot), cosine_table[phase])
                coefficient = (Decimal(count), Decimal(count))
                total = add(total, multiply(value, coefficient))
        return total

    probability, transpose = map(sum_interval, phase_coefficients(size))
    normalization = fraction_bounds(Fraction(1, 8**4 * size**2))
    pmin, pmax = multiply(probability, normalization)
    wmin, wmax = multiply(opposite(transpose), normalization)
    assert 0 < wmin <= wmax < pmin <= pmax < 1
    xmin, xmax = DOWN.divide(wmin, pmax), UP.divide(wmax, pmin)
    assert UP.subtract(wmax, wmin) < DOWN.divide(wmin, Decimal(10**8))

    def display(lower, upper):
        unit = Decimal((0, (1,), lower.adjusted()-11))
        return f"[{DOWN.quantize(lower, unit):.11E}, {UP.quantize(upper, unit):.11E}]"

    print(f"M={size}, delta=2^-{exponent}")
    print(f"  P      {display(pmin, pmax)}")
    print(f"  W      {display(wmin, wmax)}")
    print(f"  2F-1   {display(xmin, xmax)}")


if __name__ == "__main__":
    verify_constants()
    for case in ((7, 20), (9, 40), (13, 100), (17, 160)):
        verify(*case)
