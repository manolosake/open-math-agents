"""Check the fixed-photon protocol. Requires Python 3.9+ and NumPy.

The finite examples use log probabilities. Independent small Fock-space checks
build channel Kraus operators before evaluating the sector and feedback rules.
"""
from fractions import Fraction
from math import comb, exp, factorial, fsum, lgamma, log, log1p, prod, sqrt

import numpy as np


def dim(modes, photons):
    return comb(modes + photons - 1, photons)


def words(modes, photons):
    if modes == 1:
        yield (photons,)
        return
    for first in range(photons + 1):
        for rest in words(modes - 1, photons - first):
            yield (first,) + rest


def choi(modes, k, b, t):
    """Unnormalized Choi sector, using independent loss and amplifier records."""
    inputs = list(words(modes, k))
    outputs = {word: i for i, word in enumerate(words(modes, b))}
    size = len(inputs) * len(outputs)
    matrix = np.zeros((size, size))
    g = 1 + t
    for lost_count in range(max(0, k - b), k + 1):
        added_count = b - k + lost_count
        weight = t**(lost_count + added_count) / (g**(modes + k + b) * len(inputs))
        for lost in words(modes, lost_count):
            for added in words(modes, added_count):
                vector = np.zeros(size)
                for i, v in enumerate(inputs):
                    middle = tuple(n - ell for n, ell in zip(v, lost))
                    if min(middle) < 0:
                        continue
                    out = tuple(n + h for n, h in zip(middle, added))
                    multiplicity = prod(comb(n, ell) * comb(w, h)
                                        for n, ell, w, h in zip(v, lost, out, added))
                    vector[i * len(outputs) + outputs[out]] = sqrt(multiplicity)
                matrix += weight * np.outer(vector, vector)
    return matrix


def exact_sector(d, k, t):
    g, z = 1 + t, t * t
    coeffs = [comb(k, j) * comb(d + k - 1, j) for j in range(k + 1)]
    denominator = sum(c * z**j for j, c in enumerate(coeffs))
    numerator = sum(c * z**(k-j) for j, c in enumerate(coeffs))
    return denominator / g**(d+2*k), numerator / denominator


def check_matrices():
    checks = 0
    for d, k, t in [(2, 3, Fraction(1, 2)), (3, 2, Fraction(4, 5)),
                    (4, 2, Fraction(2, 3)), (3, 1, Fraction(99, 100))]:
        tf = float(t)
        p, a = exact_sector(d, k, t)
        D = dim(d, k)
        equal = choi(d, k, k, tf)
        diagonal = np.eye(D).ravel()
        np.testing.assert_allclose(np.trace(equal), float(p), rtol=2e-13)
        np.testing.assert_allclose(diagonal @ equal @ diagonal, float(p*a), rtol=2e-13)
        for r in range(1, d):
            core = choi(r, k, k, tf)
            pcore, _ = exact_sector(r, k, t)
            for b in range(k, k + 3):
                whole = choi(d, k, b, tf)
                in_index = {v: i for i, v in enumerate(words(d, k))}
                out_index = {v: i for i, v in enumerate(words(d, b))}
                zero = (0,) * (d-r)
                target = list(words(r, k))
                reduced = np.zeros_like(core)
                for excess in words(d-r, b-k):
                    ix = [in_index[u+zero] * len(out_index) + out_index[v+excess]
                          for u in target for v in target]
                    reduced += whole[np.ix_(ix, ix)]
                rank = dim(r, k) * dim(d-r, b-k)
                reduced *= dim(d, b) / rank
                factor = Fraction(dim(d, b), D) * (t / (1+t))**(b-k) / (1+t)**(d-r)
                np.testing.assert_allclose(reduced, float(factor)*core, rtol=3e-13, atol=1e-17)
                np.testing.assert_allclose(np.trace(reduced), float(factor*pcore), rtol=3e-13)
                checks += 1
    print(f"Verified full projected density matrices for {checks} feedback sectors.")


def log_bin(n, k):
    return lgamma(n+1) - lgamma(k+1) - lgamma(n-k+1)


def logsum(values):
    largest = max(values)
    return largest + log(fsum(exp(x-largest) for x in values))


def sector_logs(d, k, t):
    # Normalize before summing so the two close log moments are subtracted
    # on their own scale, even when the dimension grows exponentially.
    logc = [0.]
    for j in range(k):
        logc.append(logc[-1] + log(k-j) + log(d+k-1-j) - 2*log(j+1))
    center = max(logc)
    shifted = [x-center for x in logc]
    lz = 2*log(t)
    den = logsum([x+j*lz for j, x in enumerate(shifted)])
    num = logsum([x+(k-j)*lz for j, x in enumerate(shifted)])
    return center + den - (d+2*k)*log1p(t), num-den


def nb_tail_log(d, k, t):
    # X = sum of d geometric variables with mean t.
    # P[X >= k] equals a binomial upper tail on d+k-1 trials.
    n = d+k-1
    g = 1+t
    logprob = log_bin(n, k) + k*log(t/g) - (n-k)*log(g)
    values = [logprob]
    for j in range(k, n):
        values.append(values[-1] + log(n-j) - log(j+1) + log(t))
    return min(0., logsum(values))


def result(d, k, t, feedback=False):
    r = d-1 if feedback else d
    logp, loga = sector_logs(r, k, t)
    if feedback:
        logp += (r+k)*log1p(t) - k*log(t) - log_bin(d+k-1, k) + nb_tail_log(d,k,t)
    logD = log_bin(r+k-1, k)
    e = exp(-logD)
    a = exp(loga)
    # alpha = (Da-1)/(D-a), evaluated in inverse dimensions.
    alpha = (a-e)/(1-a*e)
    fidelity = (1+2*alpha)/(2*(2+alpha))
    logmatch = log(2+alpha) - logD - log1p(alpha*e)
    assert logp < 1e-7 and logmatch < 1e-7
    return fidelity, (logp+logmatch) / log(10), logp / log(10)


def first_k(d, t, target, feedback):
    upper = 1
    # Only used for examples for which the large-k limit exceeds target.
    while result(d, upper, t, feedback)[0] < target:
        upper *= 2
        if upper > 131072:
            raise ValueError("Example approaches its mode ceiling.")
    lower = upper//2 if upper > 1 else 0
    while upper-lower > 1:
        mid = (upper+lower)//2
        if result(d, mid, t, feedback)[0] >= target:
            upper = mid
        else:
            lower = mid
    return upper


def check_polynomials():
    count = 0
    for t in [Fraction(1, 3), Fraction(3, 4), Fraction(99, 100), Fraction(1)]:
        for d in range(1, 13):
            for k in range(1, 16):
                p, a = exact_sector(d, k, t)
                assert 0 < p <= 1 and 1 <= a <= min(t**(1-d), t**(-2*k))
                m = d-1
                # Correlation of two independent tilted binomial profiles.
                v = [comb(k, j)*t**j for j in range(k+1)]
                C = [sum(v[j]*v[j-ell] for j in range(ell,k+1)) for ell in range(m+1)]
                assert all(left >= right for left, right in zip(C, C[1:]))
                assert a == (sum(comb(m,ell)*C[ell]/t**ell for ell in range(m+1))
                             / sum(comb(m,ell)*C[ell]*t**ell for ell in range(m+1)))
                lp, la = sector_logs(d, k, float(t))
                assert abs(lp-log(float(p))) < 2e-11 and abs(la-log(float(a))) < 2e-12
                count += 1
    print(f"Verified exact rational probabilities, reversals and ceilings in {count} cases.")


def costs(B, c):
    h = lambda x: x*log(x)
    E = (B+2*c)*log(2) + 2*h(B+c)-h(B)-h(B+2*c)
    saving = (B+c)*log(2) - h(B+c)+h(B)+h(c) if c < B else 0.
    return E, E-saving


def falling(n, j):
    return factorial(n)//factorial(n-j) if j <= n else 0


def retained_a(d, m, b, s, u):
    A = d+m+b-1
    weights = [u**j * falling(m,j) * falling(b,j)
               / (factorial(j)*falling(A,j)) for j in range(min(m,b)+1)]
    total = sum(weights)
    a = 0
    for i in range(s+1):
        moment = sum(w*falling(j,i) for j,w in enumerate(weights)) / total
        rising = factorial(d+i-2)//factorial(d-2)
        a += comb(s,i)*rising*moment/(falling(m,i)*falling(b,i))
    return a


def removal_kraus(d, n, s):
    inputs = list(words(d,n))
    outputs = list(words(d,s))
    indices = {v:i for i,v in enumerate(inputs)}
    result = []
    for discarded in words(d,n-s):
        op = np.zeros((len(outputs),len(inputs)))
        for i,v in enumerate(outputs):
            whole = tuple(a+b for a,b in zip(v,discarded))
            count = prod(comb(a,b) for a,b in zip(whole,discarded))
            op[i,indices[whole]] = sqrt(count/comb(n,s))
        result.append(op)
    return result


def retained_profile(d, m, b, s, alpha):
    """Propagate Gaussian kernel coefficients through single-particle traces."""
    h = [Fraction(1)]*(min(m,b)+1)

    def step(h, first, other):
        return [(d+first-1+j)*h[j] + (alpha*(other-j)*h[j+1] if j < other else 0)
                for j in range(min(first-1,other)+1)]

    while m > s:
        h = step(h,m,b)
        m -= 1
    while b > s:
        h = step(h,b,m)
        b -= 1
    assert all(a >= b for a,b in zip(h,h[1:]))
    c = [comb(s,j)*comb(d+s-1,j) for j in range(s+1)]
    return sum(w*alpha**j*c[j] for j,w in enumerate(h)) / sum(
        w*alpha**j*c[s-j] for j,w in enumerate(h))


def check_retention():
    tests = 0
    for d,m,b in [(2,3,4),(3,2,3),(4,2,2),(3,3,1)]:
        for t in (Fraction(2,3),Fraction(99,100)):
            raw = choi(d,m,b,float(t))
            for s in range(1,min(m,b)+1):
                target = np.eye(dim(d,s)).ravel()
                value = 0.
                for a in removal_kraus(d,m,s):
                    for b_op in removal_kraus(d,b,s):
                        v = target @ np.kron(a,b_op)
                        value += v @ raw @ v
                predicted = retained_a(d,m,b,s,t**-2-1)
                np.testing.assert_allclose(value/np.trace(raw),float(predicted),rtol=2e-13)
                tests += 1
    bounds = 0
    u = Fraction(1,10)
    for d in range(2,10):
        for m in range(1,9):
            for b in range(1,8):
                for s in range(1,min(m,b)+1):
                    A = d+m+b-1
                    a = retained_a(d,m,b,s,u)
                    assert a == retained_profile(d,m,b,s,1+u)
                    assert a <= retained_profile(d,s,s,s,1+u)
                    assert a <= min((1+u)**s,(1-s*u/A)**(1-d))
                    assert (a-1)**2/(dim(d,s)-1) <= 7*u*u/A
                    bounds += 1
    print(f"Verified {tests} symmetric traces in the Fock basis and {bounds} exact moment bounds.")


def check_examples():
    t = Fraction(99,100)
    for d,k,feedback in [(384,383,False),(500,262,True),(768,192,True)]:
        r = d-1 if feedback else d
        p,a = exact_sector(r,k,t)
        D = dim(r,k)
        alpha = (D*a-1)/(D-a)
        f = (1+2*alpha)/(2*(2+alpha))
        assert f > Fraction(9,10)
        if feedback:
            n = d+k-1
            tail = Fraction(sum(comb(n,j)*99**j*100**(n-j) for j in range(k,n+1)),199**n)
            p *= (1+t)**(r+k)*tail/(dim(d,k)*t**k)
        p *= (2+alpha)/(D+alpha)
        f_float, lp, _ = result(d,k,float(t),feedback)
        assert abs(f_float-float(f)) < 2e-12
        assert abs(lp-(log(p.numerator)-log(p.denominator))/log(10)) < 2e-10
    # At finite noise, the mode converse below 257 uses rational arithmetic.
    a = t**(-255)
    D = comb(24,5)
    assert (D*a-1)/(D-a) < 13 < t**(-256)
    local_a = Fraction(17,10)**2
    local_beta = (64*local_a-1)/(64-local_a)
    flagged_f = (1+2*local_beta)/(2*(2+local_beta))
    assert Fraction(7,10) < flagged_f < Fraction(701,1000)
    assert result(257,50000,.99)[0] > .9
    print("Certified three full finite examples and the 257-mode threshold with rational arithmetic.")


def main():
    check_matrices()
    check_polynomials()
    check_retention()
    check_examples()
    print("At noise t=.99, selected uses, photons, Bell fidelity, log10 success, log10 sector:")
    for d in (260, 300, 320, 384, 500, 768, 1024):
        for feedback in (False, True):
            k = first_k(d, .99, .9, feedback)
            values = result(d,k,.99,feedback)
            print(f"{d:4} {k:5} {'feedback' if feedback else 'equal':8} "
                  f"{values[0]:.8f} {values[1]:.3f} {values[2]:.3f}")
    print("Critical example with B=8, c=2; finite values approach the two exponents:")
    for ell in (50,200,800):
        for feedback in (False, True):
            f, log10p, _ = result(8*ell,2*ell,1-1/ell,feedback)
            print(ell, feedback, f, -log10p*log(10)/ell)
    print("limits", costs(8,2))


if __name__ == "__main__":
    main()
