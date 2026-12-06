"""Independent small-matrix tests for collective-syndrome-distillation.tex."""
from itertools import product
from math import exp, log, sqrt
import numpy as np

rng = np.random.default_rng(20261203)
pauli = (np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[1, 0], [0, -1]]),
         np.array([[0, -1j], [1j, 0]]))
errors = [np.kron(p, q) for p, q in product(pauli, repeat=2)]


def close(a, b):
    np.testing.assert_allclose(a, b, atol=6e-11, rtol=4e-11)


def weights(x):
    return np.array([(1+x)/2]+[(1-x)/6]*3)


def physical(a, b, x, y):
    # Alice's filter is the complex conjugate of a; Bob's filter is b.
    matrices = np.array([b @ p @ a.conj().T for p in errors])
    prob = np.kron(weights(x), weights(y))
    survival = prob @ np.sum(abs(matrices)**2, axis=(1, 2))/4
    twice_bell = prob @ (abs(np.trace(matrices, axis1=1, axis2=2))**2)/4
    return survival, twice_bell - survival


def parity(x, y):
    return 3*(x+y+x*y)/(5+x+y+2*x*y)


def random_complex(shape):
    return rng.normal(size=shape)+1j*rng.normal(size=shape)


def two_copies():
    a0 = np.eye(4)[[0, 3]]
    check_count = 0
    for _ in range(180):
        x = rng.uniform(0, 0.95)
        y = rng.uniform(0, x)
        a, b = [random_complex((2, 4)) for j in range(2)]
        a, b = a/np.linalg.norm(a), b/np.linalg.norm(b)
        h = a.conj().T@a
        coeff = np.array([abs(np.trace(h@p))**2 for p in errors]).reshape(4, 4)
        u, v = coeff[1:, 0].sum(), coeff[0, 1:].sum()
        r = coeff.sum()-1
        lx, ly = (1+2*x)/3, (1+2*y)/3
        numerator = (x+y+x*y)*(1-r/3)+2*(x-y)*(v-u)/3
        denominator = 1+lx*ly*r+lx*(1-ly)*u+ly*(1-lx)*v
        p, w = physical(a, a, x, y)
        close(16*p, denominator)
        close(16*w, numerator)
        assert w/p <= max(x, parity(x,y)) + 1e-12
        close(physical(a, b, x, y), physical(b, a, x, y))
        pp, ww = physical(a0, a0, x, y)
        close(ww/pp, parity(x, y))
        close(2*pp, (5+x+y+2*x*y)/9)
        # The boundary determinant identity via the exact six-state qubit 2-design.
        v1 = [np.array([1, 0]), np.array([0, 1])]
        v1 += [np.array([1, z])/sqrt(2) for z in [1, -1, 1j, -1j]]
        deficit = 0
        for left, right in product(v1, repeat=2):
            z = np.kron(left, right)
            deficit += abs(np.linalg.det(np.stack([a@z, b@z])))**2/36
        close(physical(a, b, 0, 0)[1], -deficit)
        check_count += 1
    print(f"Two-copy filters, exact boundary-design averages and parity checks: {check_count}.")


def tensor(factors):
    answer = np.array([[1.]])
    for factor in factors:
        answer = np.kron(answer, factor)
    return answer


def depolarize(a, lam):
    return lam*a+(1-lam)*np.trace(a)*np.eye(2)/2


def whiten(x):
    w, u = np.linalg.eigh(x)
    return (u/np.sqrt(w)) @ u.conj().T


def block(a, b, c):
    return np.block([[a, c], [c.conj().T, b]])/2


def maxroot(k, q):
    return (k*q+sqrt(k*k*q*q+4*(1-q)))/2


def arbitrary_bob_checks():
    units = np.eye(8).reshape(8, 2, 4)
    a0 = np.eye(4)[[0, 3]]
    for step in range(140):
        x = 10**rng.uniform(-4.8, -1.9)
        y = x*rng.uniform(.72, 1)
        if step % 3 == 0:
            a = a0.copy()
        elif step % 3 == 1:
            a = a0 + 10**rng.uniform(-5, -0.2)*random_complex((2, 4))
        else:
            a = random_complex((2, 4))
        a = a/np.linalg.norm(a)
        # Each column is the output vector for an elementary Bob filter.
        survival = np.zeros((8, 8), complex)
        signal = np.zeros_like(survival)
        for chance, error in zip(np.kron(weights(x), weights(y)), errors):
            images = (units @ error @ a.conj().T).reshape(8, 4).T
            tr = images[0] + images[-1]
            survival += chance*images.conj().T @ images
            signal += chance*np.outer(tr.conj(), tr)
        inv = whiten(survival)
        maximum = np.linalg.eigvalsh(inv @ signal @ inv)[-1]-1
        assert maximum <= parity(x, y)+2e-11
        if step % 3 == 0:
            close(maximum, parity(x, y))
    print("Generalized-eigenvalue optimization over all Bob filters: 140 Alice inputs.")


def product_words():
    count = 0
    for n in [1, 2, 3, 4]:
        for _ in range(32):
            x = rng.uniform(.00001, .12)
            lam = (1+2*x)/3
            k = 2*lam/(1-lam)
            kp = 2*lam/(1+lam)
            aa, bb, cc = [], [], []
            beta, gamma, distance = 1., 1., 0.
            for i in range(n):
                u, v = [random_complex(2) for _ in range(2)]
                u, v = u/np.linalg.norm(u), v/np.linalg.norm(v)
                ai, bi, ci = [depolarize(z, lam) for z in
                               [np.outer(u, u.conj()), np.outer(v, v.conj()), np.outer(u, v.conj())]]
                q = 1-abs(np.vdot(u, v))**2
                cpbound = maxroot(kp, q)
                pptbound = maxroot(k, q)
                close(np.linalg.norm(whiten(ai) @ ci @ whiten(bi), 2), cpbound)
                close(np.linalg.norm(whiten(bi) @ ci @ whiten(ai), 2), pptbound)
                close(np.linalg.svd(ci, compute_uv=False).sum(), sqrt(1-(1-lam**2)*q))
                aa.append(ai); bb.append(bi); cc.append(ci)
                beta *= cpbound; gamma /= pptbound; distance += q
            a, b, c = tensor(aa), tensor(bb), tensor(cc)
            actual = block(a, b, c)
            reference = block(a, b, gamma*c)
            sharp = block(a, b, c/beta)
            assert np.linalg.eigvalsh(sharp)[0] >= -2e-12
            assert np.linalg.eigvalsh(block(a, b, gamma*c.conj().T))[0]>=-2e-12
            eig = np.linalg.eigvalsh(whiten(reference) @ actual @ whiten(reference))
            close(eig[[0,-1]], [(1-beta)/(1-beta*gamma), (1+beta)/(1+beta*gamma)])
            advantage=(eig[-1]-eig[0])/(eig[-1]+eig[0])
            close(advantage, beta*(1-gamma)/(1-beta*beta*gamma))
            assert advantage <= 3*x*(2+x)/(1-x)**2+1e-12
            assert beta <= exp(-(1-kp)*distance/2)+1e-12
            count += 1
    print(f"Products of nonorthogonal words with direct matrix and likelihood checks: {count}.")


if __name__ == "__main__":
    two_copies()
    arbitrary_bob_checks()
    product_words()
