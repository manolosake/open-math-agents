"""Check the information lost in one full-support bilateral parity comparison.

The rational checks use the four-letter law directly and compare it with an
independent multinomial count. The finite-margin checks also use its tilted
three-step representation, including the shrinking-margin asymptotic.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, cosh, exp, fsum, log, log1p, pi, prod, sqrt

import numpy as np


def mass_and_score(word, profiles, amplitudes):
    mass = prod(Q(1, 2) if letter == 0 else profile[letter - 1] / 2
                for letter, profile in zip(word, profiles))
    score = sum(a if letter == 0 else -a for a, letter in zip(amplitudes, word))
    return mass, score


def loss_from_words(profiles, amplitudes, x=0.1):
    width = len(profiles)
    lost = visible = full_divergence = visible_divergence = 0
    for first in product(range(4), repeat=width):
        second = tuple(i ^ 1 for i in first)
        if first > second:
            continue
        p, u = mass_and_score(first, profiles, amplitudes)
        q, v = mass_and_score(second, profiles, amplitudes)
        lost += p * q * (u-v)**2 / (p+q)
        visible += (p*u + q*v)**2 / (p+q)
        varied = [float(base) * prod(1 + x*amplitude*(1 if i == 0 else -1)
                                     for amplitude, i in zip(amplitudes, word))
                  for base, word in ((p, first), (q, second))]
        total = sum(varied)
        full_divergence += sum(prob * log(prob / float(base))
                               for prob, base in zip(varied, (p, q)))
        visible_divergence += total * log(total / float(p+q))
    assert lost + visible == sum(a*a for a in amplitudes)
    smallest = min(min(shape) for shape in profiles)
    lower_bound = (Q(4, 2**width) * smallest**width / (1 + smallest**width)
                   * sum(a*a for a in amplitudes))
    assert lost >= lower_bound
    return lost, full_divergence - visible_divergence


def multinomial_loss(width):
    total = Q(0)
    for identities in range(width + 1):
        for axes in range(width - identities + 1):
            other = width - identities - axes
            arrangements = comb(width, identities) * comb(width-identities, axes) * 2**other
            a, b = 3**identities, 3**axes
            total += arrangements * Q(a*b, a+b) * (identities-axes)**2
    return total * Q(2, 6**width)


def tilted_sum(width, x, *, derivative=False):
    a, b = (1+x)/2, (1-x)/6
    affinity = 2*(sqrt(a*b) + b)
    step = sqrt(a*b)/affinity
    # This grid integrates the Fourier polynomial exactly through degree width.
    length = 1 << (2*width + 1).bit_length()
    phase = 2*pi*np.arange(length)/length
    spectrum = np.fft.ifft((1-2*step*(1-np.cos(phase)))**width).real
    ell = log(a/b)
    ell0 = log(3)
    terms = []
    for k in range(1, min(width, 150) + 1):
        if derivative:
            integrand = k*k / cosh(k*ell0/2)
        else:
            old, new = exp(-k*ell0), exp(-k*ell)
            kl = log1p(old) - log1p(new) - k*(ell-ell0)*new/(1+new)
            integrand = cosh(k*ell/2)*kl
        terms.append(2*spectrum[k]*integrand)
    return affinity, fsum(terms)


def main():
    isotropic = (Q(1, 3),) * 3
    for width in range(1, 7):
        shape = [isotropic] * width
        lost, finite = loss_from_words(shape, [1] * width)
        assert lost == multinomial_loss(width)
        affinity, conditional = tilted_sum(width, 0, derivative=True)
        assert abs(float(lost) - affinity**width*conditional) < 1e-12
        affinity, conditional = tilted_sum(width, 0.1)
        assert abs(finite - affinity**width*conditional) < 2e-12

    profiles = [(Q(1, 10), Q(2, 5), Q(1, 2)), isotropic,
                (Q(1, 8), Q(1, 8), Q(3, 4)), (Q(1, 12), Q(1, 3), Q(7, 12))]
    for amplitudes in product((Q(0), Q(1, 3), Q(1)), repeat=4):
        loss_from_words(profiles, amplitudes)
    diagonal, _ = loss_from_words([isotropic]*4, [1, 0, 0, 0])
    two, _ = loss_from_words([isotropic]*4, [1, 1, 0, 0])
    off_diagonal = two/2 - diagonal
    assert diagonal == Q(25441, 77490) and off_diagonal == -Q(1322, 38745)
    fraction = diagonal + 3*off_diagonal
    assert fraction == multinomial_loss(4)/4 == Q(17509, 77490)
    print(f"Four-site loss matrix: diagonal {diagonal}, off-diagonal {off_diagonal}.")
    print(f"Minimum lost fraction {fraction} = {float(fraction):.9f}.")
    print("Two exact enumerations for widths 1–6; 81 anisotropic input directions satisfy the loss bound.")
    base = 1/sqrt(3) + 1/3
    variance = 1/(sqrt(3)*base)
    constant = 2*fsum(k*k / cosh(k*log(3)/2) for k in range(1, 151))/sqrt(2*pi*variance)
    for width in (256, 2048, 8192):
        x = 1/sqrt(width)
        _, tangent = tilted_sum(width, 0, derivative=True)
        _, finite = tilted_sum(width, x)
        ratios = sqrt(width)*tangent/constant, 2*sqrt(width)*finite/(x*x*constant)
        print(f"Width {width}: tangent ratio {ratios[0]:.8f}, finite-margin ratio {ratios[1]:.8f}.")
    assert all(abs(value-1) < 0.035 for value in ratios)


if __name__ == "__main__":
    main()
