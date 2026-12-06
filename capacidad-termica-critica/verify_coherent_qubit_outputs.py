"""Checks for coherent two-qubit optical outputs. Requires NumPy."""
from itertools import product
from math import exp, log, log1p, sqrt

import numpy as np


BELL = np.array([[1, 0, 0, 1], [1, 0, 0, -1],
                 [0, 1, 1, 0], [0, 1, -1, 0]], dtype=complex) / sqrt(2)
Y = np.array([[0, -1j], [1j, 0]])
SPIN = np.kron(Y, Y)


def adj(mat):
    return mat.conj().T


def vector(rng, size):
    v = rng.normal(size=size) + 1j * rng.normal(size=size)
    return v / np.linalg.norm(v)


def unitary(rng):
    columns = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
    basis, _ = np.linalg.qr(columns)
    return basis


def filter_matrix(rng, power):
    return unitary(rng) @ np.diag([exp(power), exp(-power)]) @ unitary(rng)


def probability(state, v):
    return np.vdot(v, state @ v).real


def concurrence(state):
    eigenvalues, basis = np.linalg.eigh(state)
    root = (basis * np.sqrt(np.maximum(0, eigenvalues))) @ adj(basis)
    singular = np.linalg.svd(root @ SPIN @ root.conj(), compute_uv=False)
    return max(0, 2 * singular[0] - sum(singular))


def pure_concurrence(v):
    return 2 * abs(np.linalg.det(v.reshape(2, 2)))


def bell_density(weights):
    return (BELL.T * weights) @ BELL.conj()


def partial_transpose(state):
    return state.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4)


def product_probes(rng):
    checks = 0
    for left_width in (0, .4, 2):
        for right_width in (0, .9, 2.5):
            for _ in range(24):
                a, b = filter_matrix(rng, left_width), filter_matrix(rng, right_width)
                h, g = a @ adj(a), b @ adj(b)
                product = np.kron(h, g)
                _, basis = np.linalg.eigh(product)
                probes = [basis[:, 0], vector(rng, 4), np.kron(vector(rng, 2), vector(rng, 2)), *BELL]
                determinant = np.linalg.det(h).real * np.linalg.det(g).real
                for v in probes:
                    e = probability(product, v)
                    assert pure_concurrence(v) * sqrt(determinant) <= e + 2e-11
                    assert determinant <= e * np.trace(product).real + 2e-7
                    checks += 1
    return checks


def fock_output(t):
    """Unnormalized result when each qubit uses photon levels zero and one."""
    scale = 1 + t
    state = np.diag([1/scale, t/scale**2, t/scale**2, (1+t*t)/scale**3])
    state[0, 3] = state[3, 0] = 1/scale**2
    return state / 2


def instrument(rng, low, high):
    angles = np.array([low, high])
    frame = unitary(rng)
    return [unitary(rng) @ np.diag(f(angles)) @ frame for f in (np.cos, np.sin)]


def physical_fock_checks(rng):
    leaves = moments = 0
    for delta in (.0003, .008, .032):
        t = 1-delta
        lam = delta/(2-delta)
        for q in (.025, .04, .06):
            hot = (1+q)/(1-q)
            d = 1-t/hot
            k = 2*lam/q*(1-lam**2)/(1-q)**2
            raw, ref = fock_output(t), fock_output(hot)
            for trial in range(9):
                alice = instrument(rng, .014*(1+trial), .7+.04*trial)
                bob = instrument(rng, .025*(1+trial), 1.3-.05*trial)
                powers = [s for s in (2, 4, 8) if s*d < 1]
                totals = np.zeros((3, len(powers), 2))
                for a in alice:
                    for b in bob:
                        f = np.kron(a, b)
                        state, comparison = f @ raw @ adj(f), f @ ref @ adj(f)
                        pt, ph = np.trace(state).real, np.trace(comparison).real
                        c = abs(np.linalg.det(a)*np.linalg.det(b))*delta/(1+t)**2/pt
                        assert abs(c-concurrence(state/pt)) < 3e-8
                        _, basis = np.linalg.eigh(state)
                        probes = [basis[:, 0], vector(rng, 4), np.kron(vector(rng, 2), vector(rng, 2))]
                        for j, v in enumerate(probes):
                            h = probability(state/pt, v)
                            ref_prob = probability(comparison, v)
                            cv = pure_concurrence(v)
                            assert c*pt*cv <= k*ref_prob + 1e-13
                            assert c*c*pt*pt <= k*k*ref_prob*ph + 1e-13
                            for i, s in enumerate(powers):
                                totals[j, i, 0] += pt*h*(c*cv/(k*h))**s
                                totals[j, i, 1] += pt*(c/k)**s/h**((s-1)/2)
                            leaves += 1
                for i, s in enumerate(powers):
                    m = (1-d)**s/(1-s*d)
                    assert np.max(totals[:, i, :]) <= m + 1e-10
                    moments += totals.shape[0]*totals.shape[2]
    return leaves, moments


def normalization_checks(rng):
    ratios = mixtures = 0
    for shape in (0, .6, 1.7, 2.4):
        for excess in (.0001, .003, .016, .16):
            for err in (.017, .075, .12):
                mass = (1-excess)/2
                probs = np.array([(1+excess)/2, err, (mass-err)*.51, (mass-err)*.49])
                b = min(probs[1:])
                sigma = bell_density(probs)
                for _ in range(7):
                    a = filter_matrix(rng, shape)
                    f = np.kron(a, filter_matrix(rng, shape/2))
                    filtered = f @ sigma @ adj(f)
                    p = np.trace(filtered).real
                    state = filtered/p
                    v = np.linalg.solve(adj(f), BELL[np.argmin(probs)])
                    ell = np.vdot(v, v).real
                    v /= sqrt(ell)
                    h = probability(state, v)
                    c = excess/p
                    assert abs(c-concurrence(state)) < 2e-8
                    assert abs(pure_concurrence(v)*ell-1) < 2e-10
                    assert abs(h*p*ell/b-1) < 3e-7
                    r = excess/b
                    assert abs(c*pure_concurrence(v)/h-r) < 3e-7 * max(1, r)
                    ratios += 1
                    if r > .25:
                        continue
                    y = max(.01, r)
                    theta = excess/y
                    weak = bell_density(np.array([(1+y)/2] + [(1-y)/6]*3))
                    sep = (sigma-theta*weak)/(1-theta)
                    fweak, fsep = f@weak@adj(f), f@sep@adj(f)
                    su, sz = np.trace(fweak).real, np.trace(fsep).real
                    weight = theta*su/p
                    assert 0 <= weight <= 1
                    assert su/np.linalg.norm(f, 2)**2 >= .125-1e-13
                    assert np.linalg.eigvalsh(partial_transpose(fsep/sz))[0] >= -1e-10
                    assert np.max(abs(weight*fweak/su+(1-weight)*fsep/sz-state)) < 1e-11
                    mixtures += 1
    return ratios, mixtures


def gaussian_bounds():
    checked = 0
    for n in (1, 2, 17, 191, 4096):
        for s in (2, 4, 8, 27, 155.4):
            q = 1/(16*(n+s))
            for delta in (q/200, q/7, q):
                lam = delta/(2-delta)
                d = (delta + 2*q - delta*q)/(1+q)
                assert s*d < 1 and lam <= q
                log_scale = log(2*lam/q) + n*(log1p(-lam*lam)-2*log1p(-q))
                log_moment_norm = n*(log1p(-d)-log1p(-s*d)/s)
                assert exp(log_scale+log_moment_norm) <= 64*(n+s)*delta
                checked += 1
    return checked


def small_eigenvalue_example():
    checks = 0
    for delta in (.1, .01, .001, .0001):
        t = 1-delta
        for epsilon in (.3, .1, .03, .01, .003, .001, .0001):
            f = np.kron(np.diag([1, epsilon]), np.eye(2))
            branch = f @ fock_output(t) @ f
            p = np.trace(branch)
            state = branch/p
            mu = np.linalg.eigvalsh(state)[0]
            c = max(0, 2*(state[0, 3]-sqrt(state[1, 1]*state[2, 2])))
            assert abs(c-epsilon*delta/(p*(1+t)**2)) < 1e-15
            assert .35 < p < .43
            assert .1 < mu/epsilon**2 < .23
            assert .4 < p*c**2/(delta**2*mu) < 1.7
            checks += 1
    return checks


def higher_dimensional_checks(rng):
    checks = exact = 0
    for modes, cutoff in ((1, 6), (2, 3), (3, 2)):
        levels = np.array([sum(word) for word in product(range(cutoff+1), repeat=modes)])
        order = np.argsort(levels)
        for k in (2, 3, 4, 5):
            w = int(sum(levels[order[:k]]))
            if modes == 1:
                assert 2*w == k*(k-1)
            if k == 4:
                assert w == {1:6, 2:4, 3:3}[modes]
            for lam, q in ((.047, .19), (.22, .22), (.16, .38)):
                signal = (1-lam**2)**(modes/2)*lam**levels
                thermal = (1-q)**modes*q**levels
                scale = k*((1-lam**2)/(1-q)**2)**modes*(lam/q)**(2*w/k)
                for trial in range(8):
                    if trial == 0:
                        left = right = np.eye(len(levels), dtype=complex)[order[:k]]
                    else:
                        left, right = [rng.normal(size=(k,len(levels))) + 1j*rng.normal(size=(k,len(levels)))
                                       for _ in range(2)]
                    amplitude = (left*signal) @ right.T
                    h, g = [(a*thermal) @ adj(a) for a in (left, right)]
                    reference = np.kron(h,g)
                    geometric = k*abs(np.linalg.det(amplitude))**(2/k)
                    det_bound = scale*(np.linalg.det(h).real*np.linalg.det(g).real)**(1/k)
                    assert geometric <= det_bound*(1+1e-9)
                    if trial == 0:
                        assert abs(geometric/det_bound-1) < 1e-11
                        exact += 1
                    least_vector = np.linalg.eigh(reference)[1][:,0]
                    for v in (vector(rng, k*k), least_vector, np.flipud(np.eye(k)).flatten()/sqrt(k)):
                        e = probability(reference, v)
                        gv = k*abs(np.linalg.det(v.reshape(k,k)))**(2/k)
                        assert geometric*gv <= scale*e*(1+1e-9)+1e-14
                        assert geometric <= scale*e**(1/k)*np.trace(reference).real**(1-1/k)*(1+1e-9)
                        checks += 1
    return checks, exact


if __name__ == "__main__":
    random = np.random.default_rng(88173)
    print(f"{product_probes(random)} positive-product probe comparisons")
    leaf_count, moment_count = physical_fock_checks(random)
    print(f"{leaf_count} physical Fock output probes and {moment_count} optical moment comparisons")
    ratio_count, mixture_count = normalization_checks(random)
    print(f"{ratio_count} filtered normal-form ratios and {mixture_count} separable mixture reconstructions")
    print(f"{gaussian_bounds()} Gaussian moment constants")
    print(f"{small_eigenvalue_example()} small-eigenvalue optical examples")
    higher, exact = higher_dimensional_checks(random)
    print(f"{higher} higher-dimensional probe comparisons and {exact} saturating minor bounds")
