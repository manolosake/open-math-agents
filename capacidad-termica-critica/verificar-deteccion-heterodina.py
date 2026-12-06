"""Comprobaciones racionales de la nota sobre detección heterodina."""
from fractions import Fraction
from math import comb, factorial


def arctan_bounds(x, terms):
    value = sum((-1)**i * x**(2*i+1) / (2*i+1) for i in range(terms))
    next_value = value + (-1)**terms * x**(2*terms+1) / (2*terms+1)
    return min(value, next_value), max(value, next_value)


def verify_adjacent():
    lower_a, upper_a = arctan_bounds(Fraction(1, 5), 24)
    lower_b, upper_b = arctan_bounds(Fraction(1, 239), 24)
    pi_lower = 16*lower_a - 4*upper_b
    pi_upper = 16*upper_a - 4*lower_b

    count = 0
    transmissions = [Fraction(i, 12) for i in range(12)]
    transmissions += [Fraction(1, 1000), Fraction(999, 1000)]
    for n in range(1, 41):
        for eta in transmissions:
            loss = 1 - eta
            mass = [comb(n, k)*loss**k*eta**(n-k) for k in range(n+1)]
            mean = n*loss
            assert sum(mass) == 1
            assert sum(k*p for k, p in enumerate(mass)) == mean
            gamma_second = sum(k*(k+1)*p for k, p in enumerate(mass))
            assert gamma_second - mean**2 == mean*(1+eta)

            # Gamma(k+1/2) / ((k-1)! sqrt(pi)).
            amplitude = sum(
                mass[k] * Fraction(factorial(2*k), 4**k * factorial(k)*factorial(k-1))
                for k in range(1, n+1)
            )
            lower = 1 - (1+eta)/(2*mean)
            assert pi_upper * amplitude**2 / mean <= 1
            if lower > 0:
                assert pi_lower * amplitude**2 / mean >= lower**2
            for k in range(1, n+1):
                assert 1 - loss**k <= k*eta
            count += 1
    return count


def sym_dimension(d, k):
    return comb(d+k-1, k) if k >= 0 else 0


def beta(a, b):
    return Fraction(factorial(a-1)*factorial(b-1), factorial(a+b-1))


def verify_direction():
    count = 0
    for d in (2, 3, 5, 16, 32):
        for loss in range(25):
            for j in range(loss+1):
                a, b = loss-j+1, d+j-1
                coefficient = Fraction(
                    sym_dimension(d, loss)*comb(loss, j)*(d-1),
                    sym_dimension(d-1, j),
                )
                assert coefficient*beta(a, b) == 1
                assert beta(a+1, b)/beta(a, b) == Fraction(a, d+loss)
                count += 1
    return count


def verify_adaptation():
    count = 0
    for cutoff in range(1, 21):
        for tau in range(cutoff+1, 21):
            for next_tau in range(tau+1):
                if next_tau >= cutoff:
                    split = Fraction(tau-next_tau, tau-cutoff)
                    assert 0 <= split <= 1
                    assert (tau-cutoff)*split == tau-next_tau
                    assert cutoff+(tau-cutoff)*(1-split) == next_tau
                else:
                    # Squared amplitudes of the two reflected signal components.
                    first = tau-cutoff
                    second = cutoff-next_tau
                    total = tau-next_tau
                    assert Fraction(first, total) + Fraction(second, total) == 1
                    assert first + second + next_tau == tau
                count += 1
    return count


def falling(n, j):
    return factorial(n)//factorial(n-j) if 0 <= j <= n else 0


def sector_sum(a, i, u):
    return sum(
        u**j * Fraction(falling(i, j)*falling(a-i, j), factorial(j)*falling(a, j))
        for j in range(i+1)
    )


def verify_sectors():
    count = 0
    for d in (2, 3, 5, 16, 32):
        for m in (1, 3, 7, 12):
            for r in (1, 2, 5, 12):
                a = d+m+r-1
                mass = []
                shift = []
                for i in range(min(m,r)+1):
                    dims = (sym_dimension(d,m-i)*sym_dimension(d,r-i)
                            - sym_dimension(d,m-i-1)*sym_dimension(d,r-i-1))
                    mass.append(Fraction(dims*factorial(m)*factorial(r)*factorial(d-1),
                                         factorial(i)*factorial(a-i)))
                    y = i*(a-i)-m*r
                    shift.append(y)
                    probability_up = Fraction(m-i, a-2*i)
                    up, down = a-i-m, -(m-i)
                    assert probability_up*up + (1-probability_up)*down == 0
                    assert probability_up*up**2 + (1-probability_up)*down**2 == m*(d-1)-y

                assert sum(mass) == 1
                assert sum(p*y for p,y in zip(mass, shift)) == 0
                assert sum(p*y*y for p,y in zip(mass, shift)) == m*r*(d-1)
                for u in (Fraction(0), Fraction(1, 31), Fraction(2, 13), Fraction(1, 3)):
                    values = [sector_sum(a,i,u) for i in range(len(mass))]
                    for index, (left,right) in enumerate(zip(values, values[1:])):
                        assert left <= right <= (1+u)*left
                        assert shift[index+1]-shift[index] >= d-1

                    exact_normalizer = sum(
                        u**j * Fraction(falling(m,j)*falling(r,j),factorial(j)*falling(a,j))
                        for j in range(len(mass))
                    )
                    assert sum(p*s for p,s in zip(mass, values)) == exact_normalizer
                    count += 1
    return count


if __name__ == "__main__":
    print(f"{verify_adjacent()} sectores de Fock y transmisiones")
    print(f"{verify_direction()} normalizaciones y medias de la ley angular beta")
    print(f"{verify_adaptation()} combinaciones de transmisiones")
    print(f"{verify_sectors()} sectores y parámetros para la cota de verosimilitud")
