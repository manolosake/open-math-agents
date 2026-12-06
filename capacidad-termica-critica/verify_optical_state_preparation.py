"""Verify Schmidt tail bounds and resource budgets for one optical sector."""
from fractions import Fraction
from itertools import product
from math import comb, exp, expm1, factorial, lgamma, log, log1p, log2, sqrt
from statistics import NormalDist

import numpy as np

from verify_collective_optical_distillation import binary_entropy, close, photon_contraction, state, words


def tail_bound(modes, photons, rank, overlap):
    capacity = (modes + photons - 1) / photons
    lower = (photons + rank - 1) / photons
    upper = (modes - rank) / photons
    return (max(0., sqrt(upper * overlap)
                   - sqrt(lower * max(0., capacity - overlap))) / capacity) ** 2


def attaining_vector(modes, photons, rank, tail):
    weights = np.empty(modes)
    weights[:rank] = (1 - tail) / (photons + rank - 1)
    weights[0] *= photons
    weights[rank:] = tail / (modes - rank)
    basis = words(modes, photons)
    matrix = np.zeros((modes, len(basis)))
    for i, weight in enumerate(weights):
        occupation = [0] * modes
        occupation[0] = photons - 1
        occupation[i] += 1
        matrix[i, basis.index(tuple(occupation))] = sqrt(weight)
    return matrix


def pure_coordinates(matrix, contraction, photons, rank):
    vector = matrix.reshape(-1)
    value = (vector.conj() @ (contraction @ vector)).real / photons
    singular = np.linalg.svd(matrix, compute_uv=False)
    return float(value), float(np.sum(singular[rank:] ** 2))


def check_sector_geometry():
    rng = np.random.default_rng(53401)
    caps = equalities = perturbations = mixtures = above_threshold = 0
    for modes, photons in product(range(2, 6), range(1, 5)):
        contraction = photon_contraction(modes, photons)
        dimension = len(words(modes, photons))
        maximum = (modes + photons - 1) / photons
        for rank in range(1, modes):
            width = rank * dimension
            compressed = contraction[:width, :width]
            ceiling = (photons + rank - 1) / photons
            close(np.linalg.eigvalsh(compressed)[-1] / photons, ceiling)
            caps += 1
            samples = []
            for fraction in (0., .02, .15, .40, .70, 1.):
                target = ceiling + fraction * (maximum - ceiling)
                tail = tail_bound(modes, photons, rank, target)
                matrix = attaining_vector(modes, photons, rank, tail)
                value, observed = pure_coordinates(matrix, contraction, photons, rank)
                close([value, observed], [target, tail], tol=5e-8)
                equalities += 1
                for noise in (.003, .1, .5, 1.):
                    gaussian = rng.normal(size=matrix.shape) + 1j * rng.normal(size=matrix.shape)
                    state = matrix + noise * gaussian / np.linalg.norm(gaussian)
                    state /= np.linalg.norm(state)
                    value, observed = pure_coordinates(state, contraction, photons, rank)
                    assert observed + 1e-10 >= tail_bound(modes, photons, rank, value)
                    samples.append((value, observed))
                    perturbations += 1
                    above_threshold += value > ceiling + 1e-8
            for _ in range(12):
                weights = rng.dirichlet(np.ones(len(samples)))
                value, observed = weights @ np.array(samples)
                assert observed + 1e-10 >= tail_bound(modes, photons, rank, value)
                mixtures += 1
    print(f"{caps} compressed optical operators attain the Schmidt-rank ceilings.")
    print(f"{equalities} occupation vectors attain the exact convex-roof lower bound.")
    print(f"{perturbations} perturbed Schmidt decompositions and {mixtures} ensembles satisfy the bound.")
    print(f"{above_threshold} perturbed states exceed their rank-restricted ceiling.")


def check_squeezed_budget():
    exact_cases = 0
    for uses in range(1, 11):
        for s in (Fraction(1, 60), Fraction(1, 7), Fraction(1, 3)):
            vacuum = (1 - s) ** uses
            for cutoff in (1, 2, 4):
                count = sum(comb(uses + j - 1, j) for j in range(cutoff + 1))
                assert count == comb(uses + cutoff, cutoff)
                spectrum = [vacuum * s ** j
                            for j in range(cutoff + 1)
                            for _ in range(comb(uses + j - 1, j))]
                mass = sum(spectrum)
                for modes in range(2, uses + 2):
                    for tail in (Fraction(1, 20), Fraction(1, 4), Fraction(1, 2)):
                        target = [1 - tail] + [tail / (modes - 1)] * (modes - 1)
                        ratios = [((mass - sum(spectrum[:rank])) / sum(target[rank:]))
                                  for rank in range(modes)]
                        assert min(ratios) == min(mass, (mass - vacuum) / tail)
                        exact_cases += 1
    print(f"{exact_cases} finite squeezed-resource conversions agree with exact rational tail ratios.")


def change_photon_count(matrix, modes, photons, add):
    """Apply one actual photon addition or removal channel on Bob's density operator."""
    source = words(modes, photons)
    step = 1 if add else -1
    target = words(modes, photons + step)
    target_index = {word: i for i, word in enumerate(target)}
    output = np.zeros((modes * len(target),) * 2)
    denominator = photons + modes if add else photons
    for i in range(modes):
        operator = np.zeros((len(target), len(source)))
        for column, word in enumerate(source):
            coefficient = word[i] + int(add)
            if coefficient:
                modified = list(word)
                modified[i] += step
                operator[target_index[tuple(modified)], column] = sqrt(coefficient / denominator)
        joint = np.kron(np.eye(modes), operator)
        output += joint @ matrix @ joint.T
    close(output.trace(), matrix.trace())
    return output


def check_window_channel():
    cases = 0
    for modes in (3, 4):
        basis = words(modes, modes)
        basis_index = {word: i for i, word in enumerate(basis)}
        for window in range(2, modes):
            final_dim = window * len(words(window, window))
            for signal in (Fraction(0), Fraction(1, 3), Fraction(2, 3), Fraction(1)):
                density = state(modes, modes, signal)
                output = np.zeros((final_dim, final_dim))
                predicted = Fraction(0)
                mass = Fraction(0)
                for j in range(modes + 1):
                    inside = words(window, j)
                    outside = words(modes - window, modes - j)
                    size = len(inside) * window
                    rows = [a * len(basis) + basis_index[x+y]
                            for a in range(window) for x in inside for y in outside]
                    selected = density[np.ix_(rows, rows)]
                    grouped = selected.reshape(size, len(outside), size, len(outside))
                    block = np.trace(grouped, axis1=1, axis2=3) * modes / window
                    t = Fraction(len(inside) * len(outside), len(basis))
                    probability = t * (1 - signal + Fraction(j, window)) / (2 - signal)
                    close(block.trace(), float(probability))
                    mass += probability
                    if not probability:
                        continue
                    if j == 0:
                        output += np.eye(final_dim) * (float(probability) / final_dim)
                        predicted += probability / window
                        continue
                    x = Fraction(j, window)
                    overlap = 1 + (1 - Fraction(1, window)) * signal / (1 - signal + x)
                    posterior = overlap
                    if j < window:
                        posterior = Fraction(1, window) + Fraction(2*j, window+j) * (overlap - Fraction(1, window))
                    predicted += probability * posterior
                    count = j
                    while count != window:
                        adding = count < window
                        block = change_photon_count(block, window, count, adding)
                        count += (1 if adding else -1)
                    output += block
                    cases += 1
                assert mass == 1
                close(output.trace(), 1.)
                observed = np.sum(photon_contraction(window, window) * output.T) / window
                close(observed, float(predicted))
                boundary = 1 + (1 - Fraction(1, modes)) * signal / (2 - signal)
                assert abs(observed - float(boundary)) <= 5 * sqrt(2 / window) + 11 / window
    print(f"{cases} nonzero photon-count branches verified by applying physical Kraus operators.")

    moment_cases = 0
    for modes in (9, 17, 26, 45, 83):
        for window in sorted({2, modes // 2, modes - 2}):
            means = [Fraction(comb(window+j-1, j)*comb(2*modes-window-j-1, modes-j),
                              comb(2*modes-1, modes)) for j in range(modes+1)]
            assert sum(means) == 1 and sum(j*t for j, t in enumerate(means)) == window
            variance = sum((j-window)**2 * t for j, t in enumerate(means))
            assert variance == Fraction(2*window*(modes-window), modes+1)
            moment_cases += 1
    print(f"{moment_cases} full photon-count distributions reproduce the exact variance.")


def gamma_cdf(n, value):
    """Integer-shape lower gamma from its finite Poisson sum."""
    if value <= 0:
        return 0.
    term = exp(-value + (n-1)*log(value) - lgamma(n))
    total = term
    for j in range(n-1, 0, -1):
        term *= j / value
        total += term
        if j < value and term < 1e-17 * total:
            break
    return max(0., min(1., 1 - total))


def gamma_quantile(n, probability):
    lo, hi = max(0., n-10*sqrt(n)-10), n+10*sqrt(n)+10
    for _ in range(44):
        middle = (lo+hi)/2
        if gamma_cdf(n, middle) < probability:
            lo = middle
        else:
            hi = middle
    return (lo+hi)/2


def check_statistical_comparison():
    normal = NormalDist()
    def gap(p):
        return normal.inv_cdf(.75*p) - normal.inv_cdf(.25*p)
    lo, hi = .7, 1.
    for _ in range(51):
        midpoint = (lo+hi)/2
        if gap(midpoint) < 2/sqrt(3):
            lo = midpoint
        else:
            hi = midpoint
    root = (lo+hi)/2
    close(root, .85449621556)
    print(f"Limiting physical upper bound at budget 1/3: {root:.10f}")
    for n in (49, 196, 784):
        delta = sqrt(1/(3*n))
        ratio = 2 - 1/n
        w = 1.5/ratio
        def threshold_probability(v):
            return gamma_cdf(n, (1-delta) * gamma_quantile(n, v))
        lo, hi = .6, 1.
        for _ in range(26):
            p = (lo+hi)/2
            test = (ratio-1)*threshold_probability(p*w) + threshold_probability(1-p*(1-w))
            if test < 1:
                lo = p
            else:
                hi = p
        print(f"N=K=b={n}: physical gamma-test probability ceiling {(lo+hi)/2:.7f}.")


def example():
    limit = (2 - sqrt(3)) / 4
    print(f"Formation coefficient for K=b, m=3/2: {limit:.10f}")
    print(f"Critical resource budget for limiting success one: {-4*log1p(-limit):.10f}")
    for power in (10, 30, 90, 240):
        modes = 2 ** power
        rank = int(modes / log(modes))
        first = tail_bound(modes, modes, 1, 1.5)
        lower = tail_bound(modes, modes, rank, 1.5) * log2(rank + 1)
        upper = binary_entropy(first) + first * log2(modes - 1)
        assert lower <= upper + 1e-11
        print(f"K=2^{power}: formation / log2(K) between {lower/power:.6f} and {upper/power:.6f}.")
    for budget in (.2, 1., 4.):
        mean = budget / 4
        limiting = min(1., -expm1(-mean) / limit)
        n = 10 ** 7
        delta = sqrt(budget / n)
        s = (delta / (2 - delta)) ** 2
        vacuum = exp(n * log1p(-s))
        probability = min(1., (1 - vacuum) / tail_bound(n, n, 1, 1.5))
        assert abs(probability - limiting) < .001
        j = 3
        binomial_left = vacuum * sum(comb(n + k - 1, k) * s ** k for k in range(j + 1))
        poisson_left = exp(-mean) * sum(mean ** k / factorial(k) for k in range(j + 1))
        assert abs(binomial_left - poisson_left) < .001
        print(f"N=10^7, budget={budget:g}: pure-resource success {probability:.7f}, limit {limiting:.7f}.")


if __name__ == "__main__":
    check_sector_geometry()
    check_squeezed_budget()
    check_window_channel()
    check_statistical_comparison()
    example()
