"""Verify the receiver construction, its parity records, and the matching filters.

Run with Python 3.10 or newer and NumPy. Matrix calculations use dense arrays
only for the stated small instances. Code-space counting uses rational arithmetic.
"""
from fractions import Fraction as Q
from itertools import product
from math import ceil, exp, expm1, log, log1p, log2, prod, sqrt

import numpy as np


I = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], complex)
Y = np.array([[0, -1j], [1j, 0]], complex)
Z = np.diag([1, -1]).astype(complex)
PAULIS = (I, X, Y, Z)
SINGLET = np.array([0, 1, -1, 0]) / sqrt(2)
PHI = np.outer(SINGLET, SINGLET)


def tensor(items):
    out = np.ones((1, 1), complex)
    for item in items:
        out = np.kron(out, item)
    return out


def dyad(vector):
    return np.outer(vector, vector.conj())


def trnorm(matrix):
    return np.abs(np.linalg.eigvalsh(matrix)).sum()


def weak_pair(x):
    return (1+x)/2*PHI + (1-x)/6*(np.eye(4)-PHI)


def orientations():
    for vertex in product((-1, 1), repeat=3):
        observable = sum(v*p for v, p in zip(vertex, PAULIS[1:])) / sqrt(3)
        _, vectors = np.linalg.eigh(observable)
        yield vectors[:, 1], vectors[:, 0]


def cube_extension(k, x):
    size = 2**(k+1)
    extension = np.zeros((size, size), complex)
    for base, orthogonal in orientations():
        ground = np.kron(orthogonal, tensor([base]*k).ravel())
        coherent = k*ground
        for j in range(k):
            factors = [base]*k
            factors[j] = orthogonal
            coherent -= np.kron(base, tensor(factors).ravel())
        coherent /= sqrt(k*(k+1))
        extension += ((1-k*x)*dyad(ground) + k*x*dyad(coherent))/8
    assert np.linalg.eigvalsh(extension).min() > -2e-13
    return extension


def marked_matrix(extension, marks):
    size = 2**len(marks)
    p = tensor([PAULIS[j] for j in marks])
    return np.einsum('aibj,ji->ab', extension.reshape(4,size,4,size), p)


def local_screen():
    checks = 0
    for k in range(2, 7):
        for x in (0, 0.4/k, 1/k):
            omega = cube_extension(k, x)
            np.testing.assert_allclose(marked_matrix(omega, [0]*(k-1)), weak_pair(x), atol=2e-13)
            # Exchangeability lets us enumerate axis multisets.
            s = (1+2*sqrt(2)/k)/sqrt(3)
            for nx in range(k):
                for ny in range(k-nx):
                    for nz in range(k-nx-ny):
                        count = nx+ny+nz
                        marks = [1]*nx + [2]*ny + [3]*nz + [0]*(k-1-count)
                        value = trnorm(marked_matrix(omega, marks))
                        assert value <= s**count + 3e-12
                        checks += 1
    print(f"{checks} marked trace norms and 15 isotropic marginals verified from positive matrices.")


def parity_extension(k, axes, x):
    """Compare auxiliary conditioning with an explicit positive global parent."""
    n = len(axes)
    local = cube_extension(k, x)
    raw = tensor([local]*n).reshape([2]*(2*n*(k+1)))
    sites = [site*(k+1)+party for party in range(k+1) for site in range(n)]
    raw = raw.transpose(sites + [i+n*(k+1) for i in sites])
    dimension = 2**(n*(k+1))
    raw = raw.reshape(dimension, dimension)
    parity = tensor([PAULIS[axis] for axis in axes])
    size = 2**n
    projectors = [(np.eye(size) + sign*parity)/2 for sign in (1, -1)]
    reduced = np.trace(raw.reshape(size**2, -1, size**2, 2**(n*(k-1))), axis1=1, axis2=3)
    marks = marked_matrix(local, [axes[0]] + [0]*(k-2))
    assert trnorm(marks) > 0
    discrepancy = parent_mass = 0.
    for a, b in product(projectors, repeat=2):
        ordinary = tensor([a,b])
        true = ordinary @ reduced @ ordinary
        project = tensor([a] + [b]*k)
        joint = 2**(k-1) * project @ raw @ project
        assert np.linalg.eigvalsh(joint).min() > -3e-13
        marginal = np.trace(joint.reshape(size**2, -1, size**2, 2**(n*(k-1))), axis1=1, axis2=3)
        discrepancy += trnorm(marginal-true)
        parent_mass += marginal.trace().real
        # Independent Fourier expansion of the same unnormalized marginal.
        expansion = np.zeros_like(reduced)
        sign = 1 if np.allclose(b, projectors[0]) else -1
        for bits in product((0,1), repeat=k-1):
            blocks = [marked_matrix(local, [axis*v for v in bits]) for axis in axes]
            local_order = tensor(blocks).reshape([2]*(4*n))
            perm = list(range(0,2*n,2))+list(range(1,2*n,2))
            ab = local_order.transpose(perm+[i+2*n for i in perm]).reshape(size**2, size**2)
            expansion += sign**sum(bits)*ab
        np.testing.assert_allclose(marginal, ordinary @ expansion @ ordinary, atol=4e-13)
    actual_bound = sum(prod(trnorm(marked_matrix(local, [axis*v for v in bits]))
                            for axis in axes)
                       for bits in product((0,1), repeat=k-1) if any(bits))
    assert discrepancy <= actual_bound + 2e-12 and abs(parent_mass-1) <= discrepancy+2e-12
    return discrepancy


def span_pair(a, b, n):
    mask = (1 << n)-1
    return (((a & mask) & (b >> n)) ^ ((a >> n) & (b & mask))).bit_count() % 2


def check_code_laws():
    spaces = labels = 0
    for n in (1,2,3):
        layer = {frozenset({0})}
        alphabet = set(range(4**n))
        v = Q(5,9)
        for m in range(n+1):
            total = sum(sum(v**(((q | (q >> n)) & (2**n-1)).bit_count())
                            for q in code if q) for code in layer)
            expected = Q(2**m-1,4**n-1)*((1+3*v)**n-1)
            assert total == len(layer)*expected
            spaces += len(layer)
            if m < n:
                layer = {frozenset(code | {c ^ q for c in code}) for code in layer
                         for q in alphabet-code if all(not span_pair(c,q,n) for c in code)}
        for m in range(n+1):
            binary = {frozenset({0})}
            for _ in range(m):
                binary = {frozenset(code | {c ^ q for c in code}) for code in binary
                          for q in range(1,2**n) if q not in code}
            total = sum(sum(v**q.bit_count() for q in code if q) for code in binary)
            assert total == len(binary)*Q(2**m-1,2**n-1)*((1+v)**n-1)
            labels += len(binary)
    print(f"Exact weight-enumerator means for {spaces} isotropic and {labels} binary subspaces.")


def reduce_state(matrix, keep, n):
    other = [j for j in range(n) if j not in keep]
    order = list(keep) + other
    array = matrix.reshape([2]*(2*n)).transpose(order+[j+n for j in order])
    dim, env = 2**len(keep), 2**len(other)
    return np.trace(array.reshape(dim,env,dim,env), axis1=1, axis2=3)


def check_filter_laws():
    rng = np.random.default_rng(20261202)
    count = 0
    for n in range(1,6):
        dimension = 2**n
        for _ in range(3):
            a = rng.normal(size=(2,dimension)) + 1j*rng.normal(size=(2,dimension))
            h = a.conj().T@a
            h /= h.trace()
            purities = {}
            for bits in product((0,1), repeat=n):
                keep = tuple(i for i,b in enumerate(bits) if b)
                reduced = reduce_state(h,keep,n)
                purities[bits] = np.vdot(reduced,reduced).real
            pauli_coeff = []
            for word in product(range(4), repeat=n):
                matrix = tensor([PAULIS[j] for j in word])
                pauli_coeff.append((sum(j != 0 for j in word), abs(np.trace(h@matrix))**2))
            enumerator = sum(c/3**w for w,c in pauli_coeff)
            average_weight = sum(w*c/3**w for w,c in pauli_coeff)/enumerator
            mean_subset = sum(sum(bits)*value for bits,value in purities.items())/sum(purities.values())
            assert abs((n-4*average_weight)-3*(n-2*mean_subset)) < 3e-11
            half = sum(c/6**w for w,c in pauli_coeff)
            assert half**3 <= enumerator**2 + 3e-10
            for j in range(n+1):
                tail = sum(c/3**w for w,c in pauli_coeff if w <= j)/enumerator
                assert tail <= 2**j*enumerator**(-1/3)+3e-11
            for s in (0.02, 0.1, 1/3, 0.7):
                assert sum(c*s**w for w,c in pauli_coeff) <= (1+s)**n+3e-12
            assert abs(enumerator - (2/3)**n*sum(purities.values())) < 3e-11
            for x in (0, 0.05, 0.22):
                z = (1+2*x)/(1-x)
                num = sum(z**sum(b)*purities[tuple(1-v for v in b)] for b in purities)
                den = sum(z**sum(b)*y for b,y in purities.items())
                native_num = (1+x)**n*sum(c*((1-x)/(3*(1+x)))**w for w,c in pauli_coeff)
                native_den = sum(c*((1+2*x)/3)**w for w,c in pauli_coeff)
                assert abs(num/den - native_num/native_den) < 4e-11
                count += 1
    print(f"{count} filter ratios reconstructed from Pauli weights and complementary purities.")


def index_protocol(n, t, x):
    dimension = 2**t
    h = (1+x)**t/dimension
    rest = (1-h)/(dimension**2-1)
    success = h + (2*dimension-1)*rest
    weighted = (dimension*h-1)/(dimension-1)
    individual = weighted/success
    any_success = -np.expm1((n//t)*np.log1p(-success))
    return individual, any_success


def feedback_curve():
    target = log(13)
    for bits in (128, 1024, 8192, 32768):
        block = int(bits-2*log2(bits))
        x = target/bits
        inverse = 2.0**(-block)
        signal = exp(block*np.log1p(x))
        probability_scaled = signal + (1-signal*inverse)*(2-inverse)/(1-inverse**2)
        conditional = (signal-1)/((1-inverse)*probability_scaled)
        mean_hits = (2.0**(bits-block)-inverse)*probability_scaled
        assert mean_hits > 1000
        print(f"{bits} feedback bits at bx=ln(13): matching fidelity {(1+conditional)/2:.8f}.")
    assert abs((1+conditional)/2 - 0.9) < 0.0005
    assert Q(1,3) - Q(4,9) == -Q(1,9)


def rare_success_exponent():
    target = log(13)
    for x in (0.07, 0.01, 0.001, 0.0001):
        block = ceil(target/log1p(x))
        inverse = 2.0**(-block)
        signal = exp(block*log1p(x))
        advantage = (signal-1)*(1+inverse)/((1-2*inverse)*signal+2-inverse)
        assert (1+advantage)/2 >= 0.9 - 1e-14
        scaled = signal + (1-signal*inverse)*(2-inverse)/(1-inverse**2)
        log_match = -block + log2(scaled)
        for beta in (0, target/2, 1.2*target):
            bits = int(beta/x)
            # The two-sided union probability bound remains accurate below underflow.
            log_upper = min(0.0, bits + log_match)
            log_lower = log_upper + log2(1-exp(-1))
            limiting = max(0.0, target-beta)
            assert max(abs(-x*y-limiting) for y in (log_lower, log_upper)) < 10*x
            if x == 0.07:
                one_match = 2.0**log_match
                exact = -expm1(2.0**bits * log1p(-one_match))
                assert log_lower-1e-12 <= log2(exact) <= log_upper+1e-12
            if x == 0.0001:
                print(f"90% target, xb near {beta:.5f}: success exponent "
                      f"between {-x*log_upper:.6f} and {-x*log_lower:.6f}.")



def main():
    feedback_curve()
    rare_success_exponent()
    local_screen()
    for k, axes in [(2,[3,1]), (2,[1,2,3]), (3,[1,3])]:
        discrepancy = parity_extension(k,axes,0.2)
        print(f"{k} receivers, {len(axes)} sites: four positive parents checked, total trace norm {discrepancy:.8f}.")
    check_code_laws()
    check_filter_laws()
    for t in (12,21,32):
        n = t**3 * 2**t
        x = 1/sqrt(n)
        conditional, prob = index_protocol(n, t, x)
        assert conditional > x and prob > 0.999
        print(f"Group size {t}: success {prob:.8f}, Bell advantage divided by x {conditional/x:.7f}.")
    rpauli = log2(4/(1+sqrt(3)))
    rz = 1-log2(1+1/sqrt(3))
    entropy = lambda p: -p*log2(p)-(1-p)*log2(1-p)
    rp = 1-log2(3)/2
    phase = entropy(Q(1,3)) - log2(3)/2
    assert rp < 0.25 < rpauli and phase < 0.2 < rz
    print(f"Screening and erasure thresholds: Pauli {rpauli:.8f}, {rp:.8f}; Z-only {rz:.8f}, {phase:.8f}.")


if __name__ == "__main__":
    main()
