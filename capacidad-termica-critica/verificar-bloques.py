"""Verificación del cálculo óptico y de las identidades escalares de la nota."""
from decimal import Decimal, localcontext
from fractions import Fraction
from math import comb, sqrt
from random import Random

D = Decimal
Q = Fraction


def fock_pair(delta, m):
    t = 1 - delta / 2
    denominator = 1 + t + t*t
    h, k = t*t / denominator, t.sqrt() / denominator
    middle = h**m
    corner = k**m
    upper = sum(D(comb(m, i))**2 * h**(2*(m-i)) * k**(2*i)
                for i in range(m+1))
    trace = 1 + 2*middle + upper
    return trace/denominator, 2*(corner-middle)/trace, middle/trace, (
        1/denominator, middle/denominator, corner/denominator, upper/denominator)


def smallest_cut(delta):
    t = 1 - delta/2
    m = 1
    while 4*t**(3*m) > 1:
        m += 1
    return m


def matrix_element(delta, a, b, c, d, cutoff=100):
    """Pérdidas locales y amplificador sobre las díadas del estado inicial."""
    shift = c-a
    if shift != d-b:
        return 0.0
    if shift < 0:
        return matrix_element(delta, c, d, a, b, cutoff)
    t = 1-delta/2
    gain = 1+(1-delta)/2
    trans = 0.5/gain
    result = 0.0
    for n in range(a, cutoff+1):
        loss_a = n-a
        first = (sqrt(comb(n, loss_a)*comb(n+shift, loss_a))
                 * (1-t)**loss_a * t**((a+c)/2))
        for added in range(b+1):
            before = b-added
            loss_b = n-before
            if loss_b < 0:
                continue
            second = (sqrt(comb(n, loss_b)*comb(n+shift, loss_b))
                      * (1-trans)**loss_b * trans**(before+shift/2))
            amp = (sqrt(comb(b, added)*comb(d, added))
                   * (gain-1)**added / gain**(1+(b+d)/2))
            result += 2**(-(n+1+shift/2))*first*second*amp
    return result


def low(q, t):
    return (t-q)/((1-t)*(1+q))


def high(q, t):
    return (t+q)/((1-t)*(1-q))


def gaussian_identities():
    count = 0
    for n in range(3, 18):
        for k in range(2, n):
            q, t = Q(1, n), Q(k, n)
            two = 2*q/(1+q*q)
            upper = (t+two)/(1+t*two)
            assert low(q, upper) == high(q, t)
            assert t <= upper <= t+2*q
            assert high(q, t) / low(q, t) > 1
            delta = q / 3
            cold = (2*q-(1+q)*delta)/(2-(1+q)*delta)
            assert 0 < cold < q
            assert (1+cold)*(1-q)/((1-cold)*(1+q)) == 1-delta
            assert q-cold == (1-q*q)*delta/(2-(1+q)*delta)
            count += 1
    return count


def likelihood_checks():
    count = 0
    for b in (1, 2, 10, 30):
        for d in (Q(1, 1000), Q(1, 400), Q(1, 100), Q(1, 50)):
            moments = [((1-d)**j / (1-j*d))**b for j in range(5)]
            fourth = sum((-1)**(4-j)*comb(4,j)*moments[j] for j in range(5))
            assert 0 < fourth < 20*b*b*d**4
            for degree in (0, 1, 2, 3):
                assert sum((-1)**(4-j)*comb(4,j)*j**degree
                           for j in range(5)) == 0
            count += 1
    return count


def parity_leaves(n, seed):
    """Parte el cubo con consultas binarias elegidas según cada resultado."""
    rng = Random(seed)

    def split(patterns):
        if len(patterns) == 2:
            yield patterns
            return
        masks = list(range(1, 1 << n))
        rng.shuffle(masks)
        for mask in masks:
            zero = [u for u in patterns if (bin(u & mask).count("1") % 2) == 0]
            if 0 < len(zero) < len(patterns):
                set_zero = set(zero)
                one = [u for u in patterns if u not in set_zero]
                yield from split(zero)
                yield from split(one)
                return

    return split(list(range(1 << n)))


def check_parities():
    count = 0
    for n in range(1, 7):
        size = 1 << n
        weights = [bin(j).count("1") for j in range(size)]
        for seed in range(4):
            leaves = list(parity_leaves(n, seed))
            for x in (Q(1, 100), Q(1, 10), Q(1, 4)):
                ideal = 3*(x.denominator+x.numerator)
                error = x.denominator-x.numerator
                pair_weights = [ideal**(n-w)*error**w for w in weights]
                aggregate = 0
                for u0, u1 in leaves:
                    support = u0 ^ u1
                    w = weights[support]
                    logical = [0]*4
                    for logical_bit, u in enumerate((u0, u1)):
                        for z in range(size):
                            phase = weights[support & z] % 2
                            logical[2*logical_bit+phase] += pair_weights[u | z]
                    mass = sum(logical)
                    aggregate += mass
                    observed = Q(max(0, 2*max(logical)-mass), mass)
                    a, b, j = (2+x)/3, (1-x)/3, (1+2*x)/3
                    if u0 & support and u1 & support:
                        expected = Q(0)
                        k = weights[u0 & support]
                        lo = a**(w-k)*b**k
                        hi = a**k*b**(w-k)
                        predicted = [lo, lo, hi, hi]
                    else:
                        expected = (j**w-b**w)/(a**w+b**w)
                        predicted = [a**w+j**w, a**w-j**w, b**w, b**w]
                    total_predicted = sum(predicted)
                    assert sorted(Q(z, mass) for z in logical) == sorted(
                        z/total_predicted for z in predicted)
                    assert observed == expected and observed <= 2*x
                    count += 1
                assert aggregate == (ideal+3*error)**n
    return count


def main():
    with localcontext() as ctx:
        ctx.prec = 70
        checks = 0
        for d in ("0", "0.02", "0.1", "0.35"):
            for m in range(1, 7):
                _, _, _, expected = fock_pair(D(d), m)
                entries = [(0, 0, 0, 0), (0, m, 0, m),
                           (0, 0, m, m), (m, m, m, m)]
                for entry, target in zip(entries, expected):
                    observed = matrix_element(float(d), *entry)
                    assert abs(observed-float(target)) < 2e-12 * float(target)
                    checks += 1
                assert matrix_element(float(d), 0, m, m, 0) == 0
        print(f"{checks} elementos de matriz por dos cálculos independientes.")
        print(f"{gaussian_identities()} comparaciones gaussianas racionales.")
        print(f"{likelihood_checks()} cuartos momentos racionales.")
        print(f"{check_parities()} ramas de códigos de paridad, con pesos exactos.")
        print("delta     m      P               x                 e/x")
        for d in ("0.10", "0.05", "0.02", "0.01", "0.005"):
            delta = D(d)
            m = smallest_cut(Q(d))
            p, x, e, _ = fock_pair(delta, m)
            assert e <= x/2 and x > 0
            print(f"{d:6s}  {m:3d}   {p:.8f}      {x:.7E}      {e/x:.6f}")
        gamma, order = Q(1, 6), Q(5, 2)
        assert order*(1-gamma*(order+1)) == Q(25,24)
        print("Constante en el exponente óptico", 4*D(2).ln()*D(3).ln()/3)


if __name__ == "__main__":
    main()
