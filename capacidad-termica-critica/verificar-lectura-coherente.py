"""Computations for the entanglement cost of a coherent count."""
from fractions import Fraction
from itertools import product
import math


C = 3.5
NORMALIZER = 24


def rational_tail(k, q, threshold):
    return sum(
        (math.comb(k, j) * q**j * (1 - q)**(k - j)
         for j in range(threshold, k + 1)),
        Fraction(0),
    )


def check_thinning():
    p = Fraction(1, 4)
    n = 16
    low = 2
    q = Fraction(2, 3)
    for k in range(n + 1):
        direct = sum(
            math.comb(k, d) * q**d * (1 - q)**(k - d)
            * (
                Fraction(7, 2) * rational_tail(d, 1 - 2*p, low)
                + (1+p)**(n-d) * (1-2*p)**d * (d >= low)
            )
            for d in range(k + 1)
        )
        composed = Fraction(7, 2) * rational_tail(k, q*(1-2*p), low)
        composed += (1+p)**(n-k) * (1-p)**k * rational_tail(k, q*(1-2*p)/(1-p), low)
        assert direct == composed, k
    print(f"Thinning: {n + 1} exact coefficient checks.")


def check_fourier():
    n = 5
    x = 0.21
    q = (1-x)/2
    words = list(product((0, 1), repeat=n))
    # Smooth histogram effects for three public outcomes.
    success = []
    for k in range(n + 1):
        thinned = [
            math.comb(k, j) * (2/3)**j * (1/3)**(k-j)
            for j in range(k + 1)
        ]
        probabilities = [sum(v for j, v in enumerate(thinned) if j % 3 == b)
                         for b in range(3)]
        success.append([math.sqrt(v) for v in probabilities])

    def transform_test():
        weights = [0.0] * (n + 1)
        for s in words:
            for b in range(3):
                coefficient = 0.0
                for e in words:
                    k = sum(e)
                    phase = (-1)**sum(ei*si for ei, si in zip(e, s))
                    amplitude = (1+x)**((n-k)/2) * (1-x)**(k/2)
                    coefficient += phase * amplitude * success[k][b] / 2**n
                weights[sum(s)] += coefficient**2
        return weights

    w = transform_test()
    mean = sum(j*p for j, p in enumerate(w))
    base = n*(1-math.sqrt(1-x*x))/2
    gain = n*math.sqrt(1-x*x)/4 * sum(
        math.comb(n-1, k) * q**k * (1-q)**(n-1-k)
        * sum((b-a)**2 for a, b in zip(success[k], success[k+1]))
        for k in range(n)
    )
    assert abs(sum(w)-1)<1e-12 and abs(mean-base-gain)<1e-12
    print(f"Direct Walsh transform: input {base:.9f}, output {mean:.9f}, gain {gain:.9f}.")
    mixed = 0.0
    for k in range(n-1):
        coefficient = math.comb(n-2, k) * q**k * (1-q)**(n-2-k)
        mixed += coefficient * sum(
            ((1+x)*a-2*math.sqrt(1-x*x)*b+(1-x)*c)**2
            for a, b, c in zip(success[k], success[k+1], success[k+2])
        )
    factorial = sum(j*(j-1)*p for j, p in enumerate(w))
    assert abs(factorial-n*(n-1)*mixed/16)<1e-12
    print(f"Second factorial moment by both methods: {factorial:.9f}.")



def binomial_weights(n, q):
    mode = int((n + 1) * q)
    values = [0.0] * (n + 1)
    values[mode] = 1.0
    for k in range(mode, n):
        values[k + 1] = values[k] * (n-k)*q / ((k+1)*(1-q))
    for k in range(mode, 0, -1):
        values[k - 1] = values[k] * k*(1-q) / ((n-k+1)*q)
    total = math.fsum(values)
    return [v / total for v in values]


def tails_by_length(n, q, threshold):
    tails = [0.0]*(n+1)
    inv = math.lgamma(threshold)
    log_q = (threshold - 1) * math.log(q)
    log_one_minus_q = math.log1p(-q)
    running = 0.0
    for k in range(threshold - 1, n):
        # T_(k+1) - T_k = q Prob[Bin(k,q) = threshold-1].
        logprob = (
            math.lgamma(k+1) - inv - math.lgamma(k-threshold+2)
            + log_q + (k-threshold+1)*log_one_minus_q
        )
        running += q*math.exp(logprob)
        tails[k+1] = min(running, 1.0)
    return tails


def finite_gain(m, u):
    n = m*m
    p = 1/m
    x = u/m
    low = (n-3*m+2)//3
    first = tails_by_length(n, (2/3)*(1-2*p), low)
    second = tails_by_length(n, (2/3)*(1-2*p)/(1-p), low)
    g0, g1 = [], []
    for k, (a, b) in enumerate(zip(first, second)):
        if b:
            b *= math.exp((n-k)*math.log1p(p) + k*math.log1p(-p))
        accepted = (C*a+b)/NORMALIZER
        assert 0 <= accepted < 1
        g0.append(math.sqrt(accepted))
        g1.append(math.sqrt(1-accepted))
    dist = binomial_weights(n-1, (1-x)/2)
    return n*math.sqrt(1-x*x)/4 * math.fsum(
        prob*((g0[k+1]-g0[k])**2+(g1[k+1]-g1[k])**2)
        for k, prob in enumerate(dist)
    )


def phi(y):
    return math.exp(-y*y/2)/math.sqrt(2*math.pi)


def Phi(y):
    return math.erfc(-y/math.sqrt(2))/2


def limiting_gain(u):
    def integrand(y):
        exponential = math.exp(-y-0.5)
        accept = (C*Phi(y+1)+exponential*Phi(y+2))/NORMALIZER
        derivative = (C*phi(y+1)+exponential*(phi(y+2)-Phi(y+2)))/NORMALIZER
        return phi(y+u)*derivative**2/(4*accept*(1-accept))

    # The integrand is smooth. This contrast uses ordinary floating point.
    left, right = -25.0, 15.0
    steps = 20000
    step = (right-left)/steps
    total = integrand(left)+integrand(right) + math.fsum(
        (4 if i % 2 else 2)*integrand(left+i*step) for i in range(1, steps)
    )
    return total*step/3


def show_target():
    def success(u):
        return (C+math.exp(u))*Phi((1-u)/math.sqrt(2))/NORMALIZER

    F = (1+(math.exp(3)-1)/(C+math.exp(3)))/2
    H = 1+F*math.log2(F)+(1-F)*math.log2(1-F)-(1-F)*math.log2(3)
    print(f"Flag probability: x=0 {success(0):.9f}, x=3/m {success(3):.9f}.")
    print(f"Bell pairs from the separable instrument per block: {success(3)*H:.9f}.")
    print("Coefficient of log2(n) in the entanglement generated by the coherent flag")
    for m in (16, 32, 64, 128, 256, 512):
        print(f"  m={m:3d}: {finite_gain(m, 3):.9f}")
    limit = limiting_gain(3)
    print(f"  Limit: {limit:.9f}")
    assert limit > 0
    assert abs(finite_gain(512, 3)-limit) < 3e-4


if __name__ == "__main__":
    check_thinning()
    check_fourier()
    show_target()
