"""Check photon-number bounds, optical Kraus maps, and the heralded decoder.

Run with Python 3 and NumPy. All logarithms in the rate checks are natural.
"""

from itertools import combinations, product
from math import ceil, comb, exp, log, log10, log1p, sqrt
import numpy as np


def sector_basis(modes, cutoff):
    return [word for word in product(range(cutoff + 1), repeat=modes)
            if sum(word) <= cutoff]


def loss_operators(basis, eta):
    index = {word: i for i, word in enumerate(basis)}
    for lost in basis:
        operator = np.zeros((len(basis), len(basis)))
        for column, word in enumerate(basis):
            if any(l > v for l, v in zip(lost, word)):
                continue
            received = tuple(v - l for l, v in zip(lost, word))
            coefficient = np.prod([comb(v, l) for l, v in zip(lost, word)])
            operator[index[received], column] = sqrt(
                coefficient * eta**sum(received) * (1 - eta)**sum(lost))
        yield lost, operator


def amplifier_operators(basis, gain, max_added):
    output = sector_basis(len(basis[0]), max(map(sum, basis)) + max_added)
    index = {word: i for i, word in enumerate(output)}
    for added in sector_basis(len(basis[0]), max_added):
        operator = np.zeros((len(output), len(basis)))
        for column, word in enumerate(basis):
            received = tuple(v + l for l, v in zip(added, word))
            coefficient = np.prod([comb(v + l, l) for v, l in zip(word, added)])
            operator[index[received], column] = sqrt(
                coefficient * (gain - 1)**sum(added)
                / gain**(len(word) + sum(received)))
        yield output, operator


def check_kraus_identity():
    total = 0
    for modes, cutoff in [(1, 6), (2, 4), (3, 2)]:
        basis = sector_basis(modes, cutoff)
        for t in [0.37, 0.8, 0.99]:
            physical = list(loss_operators(basis, 1 / (1 + t)))
            reference = list(loss_operators(basis, t / (1 + t)))
            tilt = np.diag([t**(-sum(word) / 2) for word in basis])
            size = len(basis)**2
            lower = np.zeros((size, size))
            upper = np.zeros_like(lower)
            completeness = np.zeros((len(basis), len(basis)))
            for (lost, actual), (_, comparison) in zip(physical, reference):
                modified = comparison @ tilt
                np.testing.assert_allclose(actual, t**sum(lost) * modified,
                                           rtol=2e-13, atol=2e-14)
                a = np.outer(actual.ravel(), actual.ravel())
                b = np.outer(modified.ravel(), modified.ravel())
                lower += a - t**(2 * cutoff) * b
                upper += b - a
                completeness += actual.T @ actual
                total += 1
            np.testing.assert_allclose(completeness, np.eye(len(basis)), atol=2e-13)
            assert min(np.linalg.eigvalsh(lower)) > -2e-12
            assert min(np.linalg.eigvalsh(upper)) > -2e-12
    print(f"Checked {total} loss operators, coherent sectors, and 18 CP inequalities.")


def check_optical_source():
    checks = 0
    for d in [2, 3, 4]:
        basis = sector_basis(d, 1)
        rails = [i for i, word in enumerate(basis) if sum(word) == 1]
        bell = np.eye(d).ravel() / sqrt(d)
        phi = np.outer(bell, bell)
        for t in [0.41, 0.88, 0.99, 1.0]:
            choi = np.zeros((d * d, d * d))
            for _, loss in loss_operators(basis, 1 / (1 + t)):
                # Two or more added photons cannot reach the accepted sector.
                for output, amp in amplifier_operators(basis, 1 + t, 1):
                    received = [i for i, word in enumerate(output) if sum(word) == 1]
                    transfer = (amp @ loss)[np.ix_(received, rails)]
                    vector = transfer.T.ravel() / sqrt(d)
                    choi += np.outer(vector, vector)
            pi = (1 + d * t * t) / (1 + t)**(d + 2)
            analytic = pi * (t * t * np.eye(d*d) + d * phi) / (d*(1 + d*t*t))
            np.testing.assert_allclose(choi, analytic, rtol=2e-13, atol=1e-15)
            checks += 1
    print(f"Checked {checks} optical source matrices from separate loss and amplifier operators.")


def decoder(dimension, advantage):
    inv = 1 / dimension
    noise = (1 - advantage * inv) / (1 - inv * inv)
    scaled_p = advantage + noise * (2 - inv)
    scaled_bell = advantage + noise * (0.5 - inv)
    return scaled_p * inv, scaled_bell / scaled_p


def check_subset_measurement():
    cases = 0
    for dim in range(2, 10):
        bell = np.eye(dim).ravel() / sqrt(dim)
        phi = np.outer(bell, bell)
        for target in [1.0 / dim, (1 + 1.0 / dim) / 2, 1.0]:
            state = target * phi + (1 - target) * (np.eye(dim*dim) - phi) / (dim*dim - 1)
            pair_state = np.zeros((4, 4))
            for i, j in combinations(range(dim), 2):
                selection = [i*dim+i, i*dim+j, j*dim+i, j*dim+j]
                pair_state += state[np.ix_(selection, selection)] / (dim - 1)
            probability = np.trace(pair_state)
            pair = np.eye(2).ravel() / sqrt(2)
            fidelity = pair @ pair_state @ pair / probability
            np.testing.assert_allclose((probability, fidelity), decoder(dim, dim*target),
                                       rtol=2e-13, atol=1e-14)
            cases += 1
    print(f"Checked all branches of {cases} two-level subset measurements.")


def rare_protocol(t, d, k):
    # Carry only the representable inverse dimension and the log probability.
    log_dim = k * log(d)
    inv = exp(-log_dim)
    log_a = k * log1p((d-1) * (1-t*t) / (1+d*t*t))
    a = exp(log_a)
    noise = (1 - a * inv) / (1 - inv*inv)
    scaled_p = a + noise * (2 - inv)
    fidelity = (a + noise * (0.5 - inv)) / scaled_p
    log_pi = log1p(d*t*t) - (d+2)*log1p(t)
    return fidelity, k*log_pi - log_dim + log(scaled_p)


def check_isotropic_frontier():
    """Compare rectangular filters and complete subset instruments to the frontier."""
    rng = np.random.default_rng(2801)
    branch_count, subset_count, target_count = 0, 0, 0
    for dim in (3, 4, 6):
        for size in range(2, dim + 1):
            unit = np.eye(size).ravel() / sqrt(size)
            for alpha in (1.05, 2.0, 6.0):
                unit_in = np.eye(dim).ravel() / sqrt(dim)
                state = (np.eye(dim*dim) + alpha*dim*np.outer(unit_in, unit_in)) / (dim*(dim+alpha))
                p_star = (size+alpha)/(dim+alpha)
                f_star = (1+size*alpha)/(size*(size+alpha))
                weight = (alpha-1)/(dim+alpha)
                total = np.zeros((size*size, size*size))
                for levels in combinations(range(dim), size):
                    keep = [dim*i+j for i in levels for j in levels]
                    total += state[np.ix_(keep, keep)] / comb(dim-1, size-1)
                np.testing.assert_allclose(np.trace(total), p_star, atol=2e-14)
                np.testing.assert_allclose((unit @ total @ unit)/p_star, f_star, atol=2e-14)
                subset_count += 1
                for fraction in (0, 0.2, 0.7, 1):
                    p = p_star + fraction*(1-p_star)
                    f = (p_star*f_star + (p-p_star)/size) / p
                    np.testing.assert_allclose(p, min(1, (size-1)*weight/(size*f-1)),
                                               atol=5e-13)
                    target_count += 1
                for _ in range(18):
                    a, b = (rng.normal(size=(size, dim)) + 1j*rng.normal(size=(size, dim))
                            for _ in range(2))
                    # Norms <= 1 make a valid physical successful filter.
                    a /= np.linalg.norm(a, ord=2)
                    b /= np.linalg.norm(b, ord=2)
                    k = np.kron(a, b)
                    output = k @ state @ k.conj().T
                    prob = np.trace(output).real
                    f = (unit @ output @ unit).real/prob
                    assert f <= f_star + 2e-13
                    assert prob*(size*f-1) <= (size-1)*weight + 2e-13
                    branch_count += 1
    print(f"Checked {subset_count} complete isotropic subset instruments, "
          f"{target_count} intermediate targets, and {branch_count} rectangular filters.")


def first_feasible(t, d, fidelity):
    k = 1
    while rare_protocol(t, d, k)[0] < fidelity:
        k += 1
    return k


def gaussian_speed(b, f):
    h = 0.5 * log(f/(1-f))
    return h - b*log1p(h/b)


def pooled_speed(budget, d, f):
    survivors = (d + 1) * log((4*f - 1) / (2*(1-f))) / (2*(d - 1))
    trials = budget / d
    required = survivors / trials
    p = (d+1) / 2**(d+2)
    if required > 1:
        return float("inf")
    if required == 1:
        deviation = -log(p)
    elif required > p:
        deviation = required*log(required/p) + (1-required)*log((1-required)/(1-p))
    else:
        deviation = 0
    return survivors*log(d) + trials*deviation


def check_query_comparison():
    """Check the channels from their common instrument on an entangled input."""
    rng = np.random.default_rng(1907)
    checks = 0
    for x in [0, 0.001, 0.07, 0.15]:
        lam = (1+2*x)/3
        a, b = (1+lam)/2, (1-lam)/2
        eta = 1-lam*lam/a
        c = lam*lam/b
        identity = np.eye(2)
        vector = rng.normal(size=4) + 1j*rng.normal(size=4)
        vector /= np.linalg.norm(vector)
        rho = np.outer(vector, vector.conj())
        bell = identity.ravel() / sqrt(2)
        phi = np.outer(bell, bell)
        for flip in [b, c]:
            ops = [np.diag([sqrt(a), lam/sqrt(a)]), np.array([[0, 0], [sqrt(b), 0]]),
                   np.array([[0, sqrt(flip)], [0, 0]]), np.diag([0, sqrt(eta-flip)])]
            np.testing.assert_allclose(sum(v.T @ v for v in ops), identity, atol=1e-14)
            expanded = [np.kron(identity, v) for v in ops]
            actual = sum(m @ rho @ m.T for m in expanded)
            if flip == b:
                marginal = rho.reshape(2, 2, 2, 2).trace(axis1=1, axis2=3)
                np.testing.assert_allclose(actual, lam*rho+(1-lam)*np.kron(marginal, identity/2))
            if flip == c:
                choi = sum(m @ phi @ m.T for m in expanded)
                pt = choi.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4)
                assert abs(min(np.linalg.eigvalsh(pt))) < 3e-15
            checks += 1
    print(f"Checked {checks} qubit instruments on a reference and the comparison's PPT boundary.")


def check_constants():
    t, f = 0.99, 0.90
    lower = ceil(log(f/(1-f)) / (-2 * log(t)))
    large_d = ceil(log((4*f-1)/(2*(1-f))) / (-2 * log(t)))
    assert (lower, large_d) == (110, 128)
    print("At t = 0.99 and target 0.90, the hard floor and large-width construction are",
          lower, "and", large_d, "photons.")
    for d in (2, 3, 8, 32, 1024):
        k = first_feasible(t, d, f)
        fidelity, log_p = rare_protocol(t, d, k)
        print(f"d={d:4d}  photons={k:3d}  modes={d*k:6d}  "
              f"F={fidelity:.8f}  log10(p)={log_p/log(10):.4f}")
    # Large but finite d: no floating comparison is used to establish the floor.
    k = 128
    assert rare_protocol(t, 1024, k)[0] > f
    b = 3*log(13)
    print(f"Two-mode asymptotic use constant {b:.8f}, "
          f"Gaussian upper exponent {gaussian_speed(b, f):.8f}, "
          f"decoder rarity exponent {1.5*log(13)*log(32/3):.8f}.")
    for b in (8, 16, 32, 48):
        print(f"B={b:2d}  universal={gaussian_speed(b,f):.5f}  "
              f"two modes={pooled_speed(b,2,f):.5f}  three modes={pooled_speed(b,3,f):.5f}")


if __name__ == "__main__":
    check_kraus_identity()
    check_optical_source()
    check_subset_measurement()
    check_isotropic_frontier()
    check_query_comparison()
    check_constants()
