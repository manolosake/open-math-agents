#!/usr/bin/env python3
"""Comprobaciones exactas para la reducción finita. Sólo requiere Python 3.9+.

Se contrasta la fórmula de Fock del estado con la acción de un operador de
dos por dos sobre polinomios homogéneos, después de transponer el lado de Bob.
Las comprobaciones no utilizan una aproximación al entrelazamiento destilable.
"""
from fractions import Fraction as Q
from math import ceil, comb, factorial, lcm


def parameters(m, s):
    c = m * (1 - s)
    n = c - s / 2
    t = (n + 1) ** 2 - c**2
    return c, n, t, 1 - (n + 1) / t, c / t


def kernel_coefficient(a, b, c, d, h, z):
    """Coeficiente de monomio sin el prefactor de Fock ni la constante 1/T."""
    result = Q(0)
    for pair in range(min(a, b) + 1):
        u, v = a - pair, b - pair
        q = c - u
        if q < 0 or v + q != d:
            continue
        weight = factorial(u) * factorial(v) * factorial(pair) * factorial(q)
        result += h ** (u + v) * z ** (pair + q) / weight
    return result


def polynomial_entry(a, c, d, h, z):
    """Coeficiente de x^a y^(c+d-a) en (Hx+Jy)^c (Jx+Hy)^d."""
    value = Q(0)
    for i in range(max(0, a - d), min(c, a) + 1):
        k = a - i
        value += (comb(c, i) * comb(d, k)
                  * h ** (i + d - k) * z ** (c - i + k))
    return value


def successful_mass(levels, t, h, z):
    """Traza del bloque de éxito. Se usa un único denominador entero."""
    denominator = lcm(h.denominator, z.denominator)
    integer_h = int(h * denominator)
    integer_z = int(z * denominator)
    degree = 2 * (levels - 1)
    powers_h = [integer_h**i for i in range(degree + 1)]
    powers_z = [integer_z ** (2*i) for i in range(levels)]
    powers_d = [denominator**i for i in range(degree + 1)]
    binomials = [[comb(a, p) for p in range(a + 1)] for a in range(levels)]
    mass = 0
    for a in range(levels):
        for b in range(a + 1):
            weight = sum(binomials[a][p] * binomials[b][p]
                         * powers_h[a + b - 2*p] * powers_z[p]
                         for p in range(b + 1))
            multiplicity = 1 if a == b else 2
            mass += multiplicity * weight * powers_d[degree - a - b]
    return Q(mass, powers_d[degree]) / t


def check_source(m, s):
    c, n, t, h, z = parameters(m, s)
    gamma = (n + 1) * (1 - (n / c)**2)
    loss = c**2 / (n * (n + 1))
    assert n > 0 and 0 < loss <= 1
    assert n * (n + 1) - c**2 == (1 - s)**2 * (m + Q(1, 4)) - Q(1, 4)
    assert gamma == s + s*(1 - 3*s/4)/c - s**2*(1 - s/2)/(4*c**2)
    assert s <= gamma <= s * (1 + 2/m)
    assert loss * (n + 1 - gamma) == n
    assert loss * n * (n + 1) == c**2
    assert 2*(n + Q(1, 2) - c) == 1 - s
    fisher = 2*(m + Q(1, 4))/((m + Q(1, 4)) * (1 - s)**2 - Q(1, 4))
    assert 0 < fisher <= 4
    assert t == (1 - s/2) * (n + 1 + c)
    assert h - z == -s/(2 - s)
    assert h + z == 1 - 1/(n + 1 + c)

    # W tiene sólo dos coherencias y dos términos diagonales de signo opuesto.
    signal = (kernel_coefficient(0, 0, 1, 1, h, z)
              + kernel_coefficient(1, 1, 0, 0, h, z)
              - kernel_coefficient(0, 1, 0, 1, h, z)
              - kernel_coefficient(1, 0, 1, 0, h, z)) / t
    assert signal == s/((1 - s/2)**2 * (n + 1 + c))
    if m == 1:
        assert signal >= s/3

    tested = 0
    for total in range(6):
        for a in range(total + 1):
            b = total - a
            for u in range(total + 1):
                v = total - u
                entry = kernel_coefficient(a, v, u, b, h, z)
                assert entry * factorial(u) * factorial(v) == polynomial_entry(a, u, v, h, z)
                tested += 1
    assert kernel_coefficient(0, 1, 0, 0, h, z) == 0
    for cutoff in (2, 4, 7):
        exact = successful_mass(cutoff, t, h, z)
        direct = sum(factorial(a) * factorial(b) * kernel_coefficient(a, b, a, b, h, z)
                     for a in range(cutoff) for b in range(cutoff)) / t
        assert direct == exact
        assert 0 < exact <= 1
        assert 1 - exact <= 2*(n/(n + 1))**cutoff <= 2*(m/(m + 1))**cutoff
    return tested


def check_fixed_noise(delta):
    minimum = ceil(1 / (1 - delta)**2)
    for multiple in (1, 2, 10):
        m = Q(multiple * minimum)
        u = delta / (1 + 1/(m*(1 - delta)))
        for s in (u, delta):
            c, n, _, _, _ = parameters(m, s)
            gamma = (n + 1)*(1 - (n/c)**2)
            loss = c**2/(n*(n + 1))
            assert 0 < loss <= 1 and loss*(n + 1 - gamma) == n
            assert s <= gamma <= s*(1 + 1/(m*(1 - delta))) < 1
            if s == u:
                assert gamma <= delta
            fisher = 2*(m + Q(1, 4))/((m + Q(1, 4))*(1 - s)**2 - Q(1, 4))
            assert 0 < fisher <= 4/(1 - delta)**2
        c, n, _, _, _ = parameters(m, delta)
        c2, n2, _, _, _ = parameters(2*m, delta)
        assert c2 - c == n2 - n == m*(1 - delta)


def main():
    if not __debug__:
        raise RuntimeError("Ejecutar sin -O para activar las comprobaciones.")
    count = 0
    for m in (Q(1), Q(2), Q(9, 4), Q(17)):
        for s in (Q(0), Q(1, 8), Q(1, 16), Q(1, 64), Q(1, 256), Q(1, 2048)):
            count += check_source(m, s)
    print(f"24 fuentes. {count} entradas de la transpuesta parcial comprobadas exactamente.")
    for delta in (Q(1, 8), Q(1, 2), Q(3, 4), Q(15, 16), Q(63, 64), Q(999, 1000)):
        check_fixed_noise(delta)
    print("Preparación y orden comprobados en seis márgenes, hasta 999/1000.")
    print("j  niveles  probabilidad de descarte (presentación decimal)")
    for j in range(3, 8):
        s = Q(1, 2**j)
        levels = 12*j
        _, n, t, h, z = parameters(Q(1), s)
        discarded = 1 - successful_mass(levels, t, h, z)
        assert 0 < discarded <= 2*(n/(n + 1))**levels <= 2*Q(1, 2)**levels
        print(f"{j:1d}  {levels:7d}  {float(discarded):.8e}")


if __name__ == "__main__":
    main()
