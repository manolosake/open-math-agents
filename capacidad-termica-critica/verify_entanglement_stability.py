"""Finite checks for continuity and optical qubit extraction."""
from fractions import Fraction
from itertools import product
from math import comb, factorial
import numpy as np
from numpy.polynomial.legendre import leggauss


def falling(n, k):
    result = 1
    for j in range(k):
        result *= n - j
    return result


def group_probability(d, q, j, modes=2):
    if q < j:
        return Fraction(0)
    return Fraction((modes*(modes+1))**j * falling(d, j) * falling(q, j) * falling(2*d-q-1, modes*j),
                    falling(3*d-1, (modes+2)*j))


def urn_probability(d, q, j, modes=2):
    """Draw Alice’s photons and then Bob’s photons in the posterior urn."""
    initial = (modes,)*j + (2*d-q-modes*j,)
    mass = {(0,)*(j+1): Fraction(1)}
    for step in range(d+q):
        new_mass = {}
        for counts, p in mass.items():
            for i, (prior, count) in enumerate(zip(initial, counts)):
                next_counts = list(counts)
                next_counts[i] += 1
                cap = 1 if step < d else 2
                if any(v > cap for v in next_counts[:j]):
                    continue
                if step+1 == d and any(v != 1 for v in next_counts[:j]):
                    continue
                key = tuple(next_counts)
                weight = Fraction(prior+count, sum(initial)+step)
                new_mass[key] = new_mass.get(key, Fraction(0)) + p*weight
        mass = new_mass
    return sum(p for counts, p in mass.items() if all(v == 2 for v in counts[:j]))


def mean_polynomial(d, eta, order):
    # For two-mode groups the numerator of F_j has degree 3j in q.
    values = [group_probability(d, q, order) for q in range(3*order+1)]
    total = Fraction(0)
    for k in range(len(values)):
        total += comb(d, k) * eta**k * values[0]
        values = [b-a for a,b in zip(values, values[1:])]
    return total


def verify_counts():
    tests = 0
    for d in range(7, 19):
        for q in range(d+1):
            for j in (1, 2):
                assert group_probability(d, q, j) == urn_probability(d, q, j)
                tests += 1
        for eta in (Fraction(0), Fraction(1, 5), Fraction(1, 2), Fraction(1)):
            for j in (1, 2):
                direct = sum(comb(d,q)*eta**q*(1-eta)**(d-q)*group_probability(d,q,j)
                             for q in range(d+1))
                assert direct == mean_polynomial(d, eta, j)
    print(tests, "one- and two-group probabilities checked against an exact sequential urn")

    eta = Fraction(1, 2)
    limit = eta*(2-eta)**2/27
    assert limit == Fraction(1, 24)
    for d in (100, 1000, 10000, 100000, 1000000):
        groups = (d-1)//2
        mean = groups*mean_polynomial(d, eta, 1)
        variance = mean + groups*(groups-1)*mean_polynomial(d, eta, 2) - mean**2
        assert 0 <= variance and abs(mean/d - limit) < Fraction(1, d)
        print(f"d={d:7}, E_0[S]/d={float(mean/d):.10f}, "
              f"standard deviation of S/d={float(variance/d**2)**.5:.8f}")


def kernel_entry(a, b, a2, b2, h, j):
    """Bargmann coefficient up to common normalization for local indices 0 or 1."""
    if a2-a != b2-b:
        return Fraction(0)
    result = Fraction(0)
    for left_pairs in range(min(a,b)+1):
        right_pairs = left_pairs + a2-a
        if right_pairs < 0:
            continue
        i = a-left_pairs
        k = b-left_pairs
        result += (h**(i+k)*j**(left_pairs+right_pairs)
                   / (factorial(i)*factorial(k)*factorial(left_pairs)*factorial(right_pairs)))
    return result


def verify_qubit():
    labels = list(product(range(2), repeat=2))
    for h in (Fraction(1, 8), Fraction(1, 4)):
        for ratio in (Fraction(1), Fraction(17, 16), Fraction(5, 4), Fraction(4, 3)):
            j = h*ratio
            matrix = {}
            for (a,b), (c,e) in product(labels, repeat=2):
                entry = Fraction(1)
                for mode in range(2):
                    entry *= kernel_entry(int(a==mode), int(b==mode), int(c==mode),
                                          int(e==mode), h, j)
                matrix[(a,b),(c,e)] = entry
            trace = sum(matrix[key,key] for key in labels)
            fid = sum(matrix[(a,a),(c,c)] for a,c in product(range(2), repeat=2))/(2*trace)
            u = ratio**2-1
            assert 2*fid-1 == u/(3+u)
            for key1,key2 in product(labels, repeat=2):
                identity = int(key1==key2)
                both_paired = int(key1[0]==key1[1] and key2[0]==key2[1])
                assert matrix[key1,key2]/trace == (identity+(1+u)*both_paired)/(6+2*u)
    print("8 two-qubit matrices reconstructed from the Gaussian kernel")


def log_matrix(matrix):
    eigen, frame = np.linalg.eigh(matrix)
    assert np.all(eigen > 0)
    return (frame*np.log(eigen)) @ frame.conj().T


def thresholds(rho, sigma):
    eigen, frame = np.linalg.eigh(sigma)
    inv = (frame*(1/np.sqrt(eigen))) @ frame.conj().T
    rates = np.linalg.eigvalsh(inv @ rho @ inv)
    return [1/t for t in rates if t > 1+1e-13]


def integral_relative_entropy(rho, sigma, nodes, weights):
    # x = 1/s. Split the integral where an eigenvalue crosses zero.
    cuts = sorted({0, 1, *thresholds(rho, sigma), *thresholds(sigma, rho)})
    total = 0.
    for left, right in zip(cuts, cuts[1:]):
        x = (left+right)/2 + nodes*(right-left)/2
        z = (1/x)[:, None, None]
        forward = np.maximum(np.linalg.eigvalsh(rho-z*sigma), 0).sum(axis=1)
        reverse = np.maximum(np.linalg.eigvalsh(sigma-z*rho), 0).sum(axis=1)
        total += (right-left)/2 * np.dot(weights, forward/x + reverse)
    return total


def verify_integral():
    states = np.array([[[1,0],[0,0]], [[0,0],[0,1]],
                       [[.5,.5],[.5,.5]], [[.5,-.5j],[.5j,.5]]], dtype=complex)
    base = np.array([.25, .20, .30, .25])
    tau = np.tensordot(base, states, axes=1)
    nodes, weights = leggauss(48)
    worst = 0.
    for i in range(1, 25):
        p = np.array([i+1, 2*i+3, 27-i, 4], dtype=float)
        p /= p.sum()
        rho = np.tensordot(p, states, axes=1)
        other = .92*rho+.08*states[i%4]
        eps = np.abs(np.linalg.eigvalsh(rho-other)).sum()/2
        omega = (1-eps)*other+eps*tau
        assert np.linalg.norm(rho@omega-omega@rho) > 1e-6
        c = (p*p/base).sum()
        direct = np.trace(rho@(log_matrix(rho)-log_matrix(omega))).real
        integrated = integral_relative_entropy(rho, omega, nodes, weights)
        worst = max(worst, abs(integrated-direct))
        bound = 2*eps*(2+max(0, np.log(c/(8*eps**2))))
        assert abs(integrated-direct) < 3e-13 and direct <= bound+1e-14
    print(f"24 noncommuting pairs, maximum quadrature error {worst:.2g}")


def verify_larger_groups():
    """Cross-check exact probabilities, Gaussian matrix elements, and rate constants."""
    count_cases = 0
    for modes in range(2, 6):
        for d in range(2*modes+1, 2*modes+8):
            for q in range(d+1):
                for named in (1, 2):
                    assert group_probability(d, q, named, modes) == urn_probability(d, q, named, modes)
                    count_cases += 1

    matrix_cases = 0
    for modes in range(2, 7):
        labels = list(product(range(modes), repeat=2))
        for ratio in (Fraction(1), Fraction(17, 16), Fraction(5, 4)):
            h = Fraction(1, 8)
            j = h*ratio
            u = ratio**2-1
            normalizer = modes*(modes+1+u)
            excess = (modes-1)*u/(modes+1+u)
            assert 0 <= excess <= u
            assert (1+excess)/modes == (1+modes*(1+u))/normalizer
            entries = {}
            for left, right in product(labels, repeat=2):
                a, b = left
                c, e = right
                entry = Fraction(1)
                for mode in range(modes):
                    entry *= kernel_entry(int(a==mode), int(b==mode), int(c==mode),
                                          int(e==mode), h, j)
                entries[left, right] = entry
            trace = sum(entries[item, item] for item in labels)
            for (left, right), entry in entries.items():
                coherent = int(left[0] == left[1] and right[0] == right[1])
                expected = (int(left == right) + (1+u)*coherent)/normalizer
                assert entry/trace == expected
            matrix_cases += 1

    coefficient_cases = 0
    for eta in (Fraction(1,1000), Fraction(1,7), Fraction(1,2), Fraction(2,3), Fraction(1)):
        previous = None
        for modes in range(2, 66):
            count_rate = (modes+1)*eta*(2-eta)**modes / 3**(modes+2)
            bound = count_rate*(modes-1)/(modes+1)**2
            if previous is not None:
                ratio = (modes-1)*modes*(2-eta)/(3*(modes-2)*(modes+1))
                assert bound/previous == ratio <= 1-eta/2 < 1
                coefficient_cases += 1
            previous = bound
    print(f"{count_cases} larger-group count probabilities checked against the sequential urn")
    print(f"{matrix_cases} one-photon matrices checked entry by entry in dimensions 2 through 6")
    print(f"{coefficient_cases} exact comparisons of successive relative-entropy bounds")


if __name__ == "__main__":
    verify_counts()
    verify_qubit()
    verify_integral()
    verify_larger_groups()
