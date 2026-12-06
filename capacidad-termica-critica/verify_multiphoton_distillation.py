"""Independent finite checks for optical distillation with an extra photon."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, factorial, log, prod, sqrt

import numpy as np


def check(actual, target, tol=2e-11):
    np.testing.assert_allclose(actual, target, rtol=tol, atol=tol)


def falling(n, k):
    return prod(n - j for j in range(k))


def rising(n, k):
    return prod(n + j for j in range(k))


def count_formula(d, q, modes, a, b, groups):
    if groups * a > d or groups * b > q:
        return Fraction(0)
    base = Fraction(rising(modes, a + b), factorial(a) * factorial(b))
    return base**groups * Fraction(
        falling(d, groups * a) * falling(q, groups * b) * falling(2*d-q-1, modes*groups),
        falling(3*d-1, groups*(modes+a+b)))


def urn_count(d, q, modes, a, b, groups):
    """Sequentially sample the two multinomials from the shared Dirichlet urn."""
    initial = (modes,) * groups + (2*d-q-modes*groups,)
    law = {(0,) * (groups+1): Fraction(1)}
    for step in range(d + q):
        next_law = {}
        target = a if step < d else a+b
        for counts, probability in law.items():
            for i, count in enumerate(counts):
                updated = list(counts)
                updated[i] += 1
                if any(n > target for n in updated[:groups]):
                    continue
                if step+1 in (d, d+q) and any(n != target for n in updated[:groups]):
                    continue
                key = tuple(updated)
                weight = Fraction(initial[i] + count, sum(initial) + step)
                next_law[key] = next_law.get(key, 0) + probability * weight
        law = next_law
    return sum(p for state, p in law.items() if all(k == a+b for k in state[:groups]))


@lru_cache(None)
def occupations(modes, number):
    if modes == 1:
        return ((number,),)
    return tuple((k,) + tail for k in range(number, -1, -1)
                 for tail in occupations(modes-1, number-k))


def add_particle(occ, mode):
    return tuple(v + (i == mode) for i, v in enumerate(occ))


@lru_cache(None)
def optical_operators(modes, photons):
    basis = occupations(modes, photons)
    lower = occupations(modes, photons-1)
    larger = occupations(modes, photons+1)
    dim = len(basis)
    remove = [np.zeros((len(lower), dim)) for _ in range(modes)]
    symmetric_embedding = np.zeros((modes * dim, len(larger)))
    for i in range(modes):
        for k, occ in enumerate(lower):
            remove[i][k, basis.index(add_particle(occ, i))] = sqrt(occ[i]+1)
        for k, occ in enumerate(basis):
            symmetric_embedding[i*dim+k, larger.index(add_particle(occ, i))] = sqrt((occ[i]+1)/(photons+1))
    contraction = np.block([[remove[i].T @ remove[j] for j in range(modes)] for i in range(modes)])
    projector = symmetric_embedding @ symmetric_embedding.T
    return contraction, projector


def partial_transpose(matrix, alice):
    bob = len(matrix) // alice
    return matrix.reshape(alice, bob, alice, bob).transpose(2, 1, 0, 3).reshape(matrix.shape)


def optical_state(modes, photons, u):
    contraction, _ = optical_operators(modes, photons)
    matrix = np.eye(len(contraction)) + (1+u)*contraction
    return matrix / matrix.trace()


def amplifier_branch(modes, photons, t):
    """Compute the physical, unnormalized output by summing amplifier Kraus vectors."""
    basis = occupations(modes, photons)
    dim = len(basis)
    loss = t/(1+t)
    vacuum_weight = loss * t**photons / (1+t)**(modes+photons)
    result = vacuum_weight * np.eye(modes*dim) / modes
    single_weight = (1-loss) * t**(photons-1) / (1+t)**(modes+photons)
    for added in occupations(modes, photons-1):
        vec = np.zeros(modes*dim)
        for i in range(modes):
            vec[i*dim + basis.index(add_particle(added, i))] = sqrt((1+added[i])/modes)
        result += single_weight * np.outer(vec, vec)
    return result


def witness(state, modes, photons):
    _, projector = optical_operators(modes, photons)
    return -float(np.trace((np.eye(len(state))-projector) @ partial_transpose(state, modes)))


def edge_minimum(x, b, r, k):
    alpha, beta, h = (1-x)/6, (1+2*x)/6, (2+x)/6
    n0, n1 = h+alpha*r, alpha+h*r
    a = (h*k+alpha*r*(b-k))/n0
    c = (alpha*(k+1)+h*r*(b-k-1))/n1
    z = -beta*sqrt(r*(b-k)*(k+1)/(n0*n1))
    det = h * (alpha*k*(k+1) + alpha*r*r*(b-k)*(b-k-1)
               + r*(h*k*(b-k-1) - x*(b-k)*(k+1)/2)) / (n0*n1)
    high = (a+c+np.hypot(a-c, 2*z))/2
    return det/high


def full_filter_minimum(x, modes, b, r):
    """Form the full quadratic form in both Bob columns from the physical witness."""
    _, projector = optical_operators(modes, b)
    dim = len(projector) // modes
    q = (np.eye(len(projector))-projector).reshape(modes, dim, modes, dim)[:2, :, :2, :]
    swap = np.eye(4).reshape(2, 2, 2, 2).transpose(1, 0, 2, 3).reshape(4, 4)
    alpha, beta, h = (1-x)/6, (1+2*x)/6, (2+x)/6
    rho_pt = (alpha*np.eye(4) + beta*swap).reshape(2, 2, 2, 2)
    alice = np.array([1, sqrt(r)])
    form = (b+1)*np.einsum("abcd,cnam,a,c->dnbm", rho_pt, q, alice, alice).reshape(2*dim, 2*dim)
    weights = np.repeat(np.sqrt([h+alpha*r, alpha+h*r]), dim)
    return np.linalg.eigvalsh(form / np.outer(weights, weights))[0]


def maximizing_edge(x, b):
    """Ternary search on the small edge, checked against a grid at tested margins."""
    left, right = 0., 3*x/((1-x)*(b-1))
    limit = right
    def value(r):
        return -edge_minimum(x, b, r, 0)/(b+1)
    for _ in range(90):
        a, c = (2*left+right)/3, (left+2*right)/3
        if value(a) < value(c):
            left = a
        else:
            right = c
    peak = value((left+right)/2)
    assert peak >= max(value(r) for r in np.linspace(0, limit, 301)) - 1e-16
    return peak


def reverse_filter(b, u, t=None):
    """Direct product-filter computation. All rotated Bob outcomes have the same law."""
    if t is None:
        t = sqrt(b*(b+1)/2)
    A = np.diag([1/sqrt(t), 1.])
    B = np.zeros((2, b+1))
    B[0, 0], B[1, 1] = sqrt(b/t), 1
    B *= sqrt((b+1)/(1+b/t))
    kraus = np.kron(A, B)
    output = kraus @ optical_state(2, b, u) @ kraus.T
    p = output.trace()
    bell = np.array([1., 0., 0., 1.])/sqrt(2)
    excess = 2*(bell @ output @ bell)/p - 1
    L = b*(b+1)/t + 2*b + 2*t
    J = L-(1+t)*(1+b/t)
    check([p, excess], [(L+u*J)/((b+t)*(b+2+b*u)), (b+1)*u/(L+u*J)])
    return p, excess


def rational_collective_trace():
    words = list(product((0, 1), repeat=3))
    def sym(a, b):
        return Fraction(int(sum(a) == sum(b)), comb(3, sum(a)))
    def effect(i, j):
        if i == j == (0, 0):
            return Fraction(8, 9)
        return Fraction(int(sum(i) == sum(j) == 1), 2)
    X = Y = Z = Fraction(0)
    for a, b, c, d in product(words, repeat=4):
        w = prod(effect(i, j) for i, j in zip(zip(a, b), zip(c, d)))
        X += w*(a == c)*sym(b, d)
        Y += w*sym(a, c)*(b == d)
        Z += w*sym(a, c)*sym(b, d)
    return X, Y, Z


def collective_filter(u):
    """Apply the actual six-qubit filter, then evaluate the optical output witness."""
    symmetric_pair = np.array([[1, 0, 0], [0, 1/sqrt(2), 0],
                               [0, 1/sqrt(2), 0], [0, 0, 1]])
    encoder = np.kron(np.eye(2), symmetric_pair)
    state = encoder @ optical_state(2, 2, u) @ encoder.T
    axes = (0, 3, 1, 4, 2, 5)
    in_layers = np.kron(state, state).reshape((2,)*12).transpose(axes + tuple(i+6 for i in axes))
    A = np.array([[sqrt(8/9), 0, 0, 0], [0, 1/sqrt(2), 1/sqrt(2), 0]])
    kraus = np.kron(np.kron(A, A), A)
    output = kraus @ in_layers.reshape(64, 64) @ kraus.T
    compressed = encoder.T @ output @ encoder
    p = output.trace()
    check(compressed.trace(), p)
    v = witness(compressed/p, 2, 2)
    return p, 6*v/(1-3*v)


def main():
    counts = 0
    for modes, a, b, groups in product((2, 3), (1, 2), (1, 2, 3), (1, 2)):
        for d in (modes*groups+1, modes*groups+3):
            for q in range(d+1):
                assert count_formula(d, q, modes, a, b, groups) == urn_count(d, q, modes, a, b, groups)
                counts += 1
    print(f"{counts} exact count probabilities agree with the independent urn.")
    matrices = 0
    for modes, b, t in product((2, 3, 4), (1, 2, 3, 4), (.31, .72, .95, 1.)):
        dim = comb(modes+b-1, b)
        actual = amplifier_branch(modes, b, t)
        prob = dim*t**(b-1)*(modes*t*t+b)/(modes*(1+t)**(modes+b+1))
        u = t**-2-1
        C, P = optical_operators(modes, b)
        check(partial_transpose(C, modes), (b+1)*P-np.eye(len(P)))
        check(actual.trace(), prob)
        check(actual/prob, optical_state(modes, b, u))
        check(witness(actual/prob, modes, b), b*(modes-1)*u/((b+1)*(modes+b+b*u)))
        matrices += 1
    print(f"{matrices} amplifier matrices, optical probabilities, and witnesses verified.")
    forms = 0
    for modes, b, x, r in product((2, 3, 4), (2, 3, 4), (.002, .07), (.0008, .011, .5, 1., 701.)):
        expected = min(edge_minimum(x, b, r, k) for k in range(b))
        # A column in the fully aligned isolated occupation can also minimize a positive quotient.
        alpha, h = (1-x)/6, (2+x)/6
        isolated = [b*h/(h+alpha*r), b*h*r/(alpha+h*r)]
        check(full_filter_minimum(x, modes, b, r), min(expected, *isolated))
        forms += 1
    print(f"{forms} full occupation-space filters agree with the two-mode reduction.")
    for b in (2, 3, 5, 9):
        x = 1e-5
        v = maximizing_edge(x, b)
        check(v/x**2, 9*b/(4*(b*b-1)), 9e-5)
    for x in (.05, .01, .001, .00001):
        v = maximizing_edge(x, 2)
        print(f"x={x:.5f}: largest two-mode optical margin divided by x^2 = {6*v/(1-3*v)/x**2:.8f}")
    for b, u in product(range(1, 9), (0, 1e-4, .03, .4)):
        reverse_filter(b, u)
    p0, _ = reverse_filter(2, 0)
    check(p0, sqrt(3)-1)
    print("32 reverse filters agree with both exact probability and exact fidelity.")
    lower_units = [10000, 4534, 3087, 2455, 2107, 1889, 1739, 1631]
    s = Fraction(60993429, 16777216)
    assert s < Fraction(11, 3)
    certified = Fraction(0)
    numerical = 0.
    for b, units in enumerate(lower_units, start=1):
        shape = 17*b*b+29*b+8
        gain = Fraction(9*(b+1)*(b+2), shape)
        trans = Fraction(shape, (b+2)**2*(4*b+2))
        weight = Fraction((b+1)*(b+2), 3*2**b)*trans
        assert 0 < gain <= 1 and Fraction(units, 10000)**3 <= gain**11
        certified += weight*Fraction(units, 10000)
        numerical += float(weight)*float(gain)**float(s)
        ratio = (b+2)/3
        step = 1e-5
        check(reverse_filter(b, 0, ratio)[0], float(trans))
        measured = (reverse_filter(b, step, ratio)[1]-reverse_filter(b, -step, ratio)[1])/(2*step)
        check(3*measured, float(gain), 1e-9)
    assert certified == Fraction(981836644799, 560102400000) and certified > Fraction(7, 4)
    print(f"Eight photon counts give a certified factor of at least {certified} > 7/4; numerical factor {numerical:.8f}.")
    X, Y, Z = rational_collective_trace()
    assert X == Y == Fraction(6001, 1458) and Z == Fraction(3985, 1458)
    prob, gain = Z/16, (X+Y)/Z-2
    step = 1e-5
    measured_gain = (collective_filter(step)[1]-collective_filter(-step)[1])/(2*step)
    check(collective_filter(0), [float(prob), 0.])
    check(measured_gain, float(gain), 2e-9)
    print(f"Collective probability {prob}, gain {gain}, recurrence exponent {log(2/prob)/log(gain):.8f}.")
    # Taylor coefficient of binary relative entropy from the independent spectral weights.
    q0, derivative = Fraction(2, 3), Fraction(1, 6)
    assert derivative**2/(2*q0*(1-q0)) == Fraction(1, 16)
    print("The quadratic comparison coefficient is 1/(16 ln 2).")


if __name__ == "__main__":
    main()
