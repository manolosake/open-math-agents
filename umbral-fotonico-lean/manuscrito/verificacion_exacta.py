"""Exact arithmetic checks for the photon-sector threshold note. Python 3.8+."""
from collections import Counter, defaultdict
from csv import DictReader
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial
from pathlib import Path


def choose(n, j):
    return comb(n, j) if 0 <= j <= n else 0


@lru_cache(maxsize=256)
def spectral_rows(m, k):
    q = min(m, k)
    rows = []
    for ell in range(q + 1):
        row = [0] * (q + 1)
        for i in range(q - ell + 1):
            base = choose(m - ell, i) * choose(k - ell, i)
            for r in range(ell + 1):
                row[i + r] += (-1)**r * choose(ell, r) * base
        rows.append(row)
    return rows


def spectrum(s, m, k, h):
    rows = spectral_rows(m, k)
    if h == 0:
        return [Q(1)] * len(rows)
    D = s + m + k - h - 1
    weights = [Q((-1)**(j-h) * choose(j-1, h-1), choose(D, j))
               for j in range(h, min(m, k) + 1)]
    return [sum((w * c for w, c in zip(weights, row[h:])), Q(0)) for row in rows]


def acceptance(s, m, k, h):
    if h == 0:
        return Q(1)
    D = s + m + k - h - 1
    return Q(sum(choose(m, i) * choose(D-m, k-i)
                 for i in range(h, min(m, k) + 1)), choose(D, k))


def edge_spectrum(s, m, k):
    # Valid for the penultimate threshold, 2 <= m <= k.
    b = k - m + 1
    return [(-1)**ell * Q(choose(k-ell, m-ell), choose(s+k, m-1)) *
            (Q((m-ell)**2, b) - ell - Q(m*(m-1), s+b))
            for ell in range(m+1)]


def auxiliary_complement(m, k, h, ell):
    """Symmetric factorial expression on the auxiliary, two-mode slot space."""
    if not h or not ell:
        return Q(0)
    n = m + k
    return sum(((-1)**v * Q(
        factorial(n-v) * factorial(m-1-v) * factorial(k-1-v),
        factorial(v) * factorial(h-1-v) * factorial(n-h-v) *
        factorial(ell-1-v) * factorial(n-ell-v))
        for v in range(min(h, ell))), Q(0))


def second_complement(m, k, ell):
    if ell == 0:
        return Q(0)
    a, b = m - 1, k - 1
    d, e = m - ell, k - m
    x = Q(d * (d + e + 1), a)
    ratio = Q(comb(a, d), comb(b + 1 + d, d))
    return Q(a + b + 1, b * (b + 1)) * (e + (a + b) * x) * ratio


def check_auxiliary():
    labels = 0
    for m in range(1, 17):
        for k in (m, m+1, m+5, 3*m+2):
            for h in range(m+1):
                values = spectrum(1, m, k, h)
                for ell, value in enumerate(values):
                    complement = auxiliary_complement(m, k, h, ell)
                    assert 1 - value == complement == auxiliary_complement(m, k, ell, h)
                    assert abs(value) <= 1
                    if h == 2:
                        assert complement == second_complement(m, k, ell)
                    labels += 1
    # Compare with the defining spectral polynomials outside the Newton certificate.
    physical = 0
    for s, m, k in ((2, 65, 65), (2, 71, 103), (3, 67, 68), (11, 66, 210)):
        values = spectrum(s, m, k, 2)
        assert max(map(abs, values)) == values[0] == acceptance(s, m, k, 2)
        if s == 2:
            assert values[0] == 1 - Q(m+k, comb(m+k, m))
        auxiliary = spectrum(1, m, k, 2)
        for ell, value in enumerate(auxiliary):
            assert 1-value == second_complement(m, k, ell)
        physical += len(values)
    return labels, physical


def check_label_branching():
    """Check the two spin-1/2 branching weights using the original spectra."""
    components = 0
    for s in (2, 3, 7):
        for m in range(2, 11):
            for k in (m, m+4):
                for h in range(1, m+1):
                    previous = spectrum(s, m-1, k, h)
                    same_slots = spectrum(s-1, m, k, h)
                    physical = spectrum(s, m, k, h)
                    D = s+m+k-h-1
                    for ell, value in enumerate(physical):
                        down = Q(ell * (k+1-ell), m * (m+k+1-2*ell))
                        assert 0 <= down <= 1
                        lifted = (down * previous[ell-1] if down else 0)
                        if down < 1:
                            lifted += (1-down) * previous[ell]
                        assert value == Q(D-m, D)*same_slots[ell] + Q(m, D)*lifted
                        components += 1
    return components


def check_central():
    checked = certified = 0
    for m in range(1, 11):
        for k in (m, m+4):
            n = m+k
            for h in range(1, m+1):
                values = spectrum(2, m, k, h)
                c = Q(comb(n, h-1), comb(n, m))
                for ell in range(1, m+1):
                    L = comb(n+1, ell)
                    B = Q((h-1)*(n+1-h)*ell*(n+1-ell), (n+1)*m*k)
                    term = total = c*L
                    for v in range(min(h-1, ell)):
                        term *= -Q((h-1-v)*(ell-v)*(n+1-h-v)*(n+1-ell-v),
                                   (m-v)*(k-v)*(n+1-v)*(v+1))
                        total += term
                    assert total == 1-values[ell]
                    if B <= 1-Q(1, L) and c*(1+L) <= 2:
                        assert c <= c*L*(1-B) <= total <= c*L <= 2-c
                        certified += 1
                    checked += 1
    return checked, certified


def grid():
    thresholds = components = sufficient = 0
    for s in (2, 3, 4, 7, 13, 32):
        for m in range(1, 15):
            for k in range(m, m+6):
                for h in range(1, m+1):
                    ev = spectrum(s, m, k, h)
                    p = acceptance(s, m, k, h)
                    assert ev[0] == p == max(map(abs, ev)), (s, m, k, h)
                    if h == 1:
                        t = s-2
                        A = s+m+k-1
                        assert all(1-x == Q(A*factorial(t+m)*factorial(t+k),
                            factorial(A-ell)*factorial(t+ell)) for ell, x in enumerate(ev))
                    if h == m-1:
                        assert ev == edge_spectrum(s, m, k)
                    if h < m:
                        delta = Q(h*(m+k-2*h), m*k)
                        rho = Q(h*(m-h)*(k-h), (h+1)*(s+m+k-2*h-1))
                        if rho <= delta / (2 + delta):
                            sufficient += 1
                            rows = spectral_rows(m, k)
                            assert all(abs(row[h]) <= (1-delta)*rows[0][h] for row in rows[1:])
                    thresholds += 1
                    components += len(ev)
    return thresholds, components, sufficient


def occupations(s, n):
    if s == 1:
        yield (n,)
    else:
        for a in range(n+1):
            for rest in occupations(s-1, n-a):
                yield (a,) + rest


def fock_pair_matrix(s, m, k):
    # In the unnormalized monomial basis annihilation contributes the occupation.
    # Creation increments the occupation with coefficient one.
    basis = list(product(occupations(s, m), occupations(s, k)))
    index = {pair: i for i, pair in enumerate(basis)}
    n = len(basis)
    C = [[0]*n for _ in basis]
    for col, (a,b) in enumerate(basis):
        for i in range(s):
            if a[i]*b[i] == 0:
                continue
            for j in range(s):
                u, v = list(a), list(b)
                u[i] -= 1
                v[i] -= 1
                u[j] += 1
                v[j] += 1
                C[index[tuple(u),tuple(v)]][col] += a[i]*b[i]
    return basis, index, C


def shifted_product(C, x, M):
    # Integer matrix (C-xI)M. Fock matrices have few nonzero entries.
    out = [[-x*t for t in row] for row in M]
    for i, row in enumerate(C):
        for a, entry in enumerate(row):
            if entry:
                for j, value in enumerate(M[a]):
                    out[i][j] += entry*value
    return out


def rank(rows):
    rows = [list(map(Q, row)) for row in rows]
    pivot = 0
    for j in range(len(rows)):
        lead = next((i for i in range(pivot, len(rows)) if rows[i][j]), None)
        if lead is None:
            continue
        rows[pivot], rows[lead] = rows[lead], rows[pivot]
        for i in range(pivot+1, len(rows)):
            if rows[i][j]:
                ratio = rows[i][j]/rows[pivot][j]
                rows[i] = [a-ratio*b for a, b in zip(rows[i], rows[pivot])]
        pivot += 1
    return pivot


def fock_checks(s, m, k):
    basis, index, C = fock_pair_matrix(s, m, k)
    n = len(basis)
    I = [[int(i==j) for j in range(n)] for i in range(n)]
    blocks = defaultdict(list)
    for i, (a,b) in enumerate(basis):
        blocks[tuple(x+y for x,y in zip(a,b))].append(i)
    pair_eigen = [a*(s+m+k-1-a) for a in range(min(m,k)+1)]
    T = [[Q(0)]*n for _ in range(n)]
    for h in reversed(range(len(pair_eigen))):
        M = I
        den = 1
        for a, value in enumerate(pair_eigen):
            if a != h:
                M = shifted_product(C, value, M)
                den *= pair_eigen[h]-value
        for i in range(n):
            for j in range(n):
                T[i][j] += Q(M[i][j], den)
        # Transpose only Bob's row and column indices. The product basis change
        # gives a similarity after transposition, preserving the spectrum.
        S = [[T[index[a,d]][index[c,b]] for c,d in basis] for a,b in basis]
        assert all(not S[i][j] or all(x+y == u+v for x,y,u,v in zip(a,b,c,d))
                   for i,(a,b) in enumerate(basis) for j,(c,d) in enumerate(basis))
        expected = Counter()
        for ell, lam in enumerate(spectrum(s, m, k, h)):
            r = m+k-ell
            def dim(degree):
                return choose(s+degree-1, degree)
            expected[lam] += dim(r)*dim(ell)-dim(r+1)*dim(ell-1)
        for lam, mult in expected.items():
            found = sum(len(g)-rank([[S[i][j]-lam*(i==j) for j in g] for i in g])
                        for g in blocks.values())
            assert found == mult, (s,m,k,h,lam,found,mult)
        assert sum(expected.values()) == n
        aligned = index[((m,)+(0,)*(s-1), (k,)+(0,)*(s-1))]
        assert T[aligned][aligned] == acceptance(s, m, k, h) == max(map(abs, expected))
    return len(pair_eigen)


@lru_cache(maxsize=8192)
def swap_column(s, m, k, h, a, b):
    """Column of M on uniform symmetric strings with a and b marked modes."""
    D = s+m+k-h-1
    column = defaultdict(Q)
    for j in range(h, min(m,k)+1):
        coeff = Q((-1)**(j-h)*choose(j-1,h-1), choose(D,j))
        for i in range(j+1):
            alice = choose(a,i)*choose(m-a,j-i)
            for r in range(j+1):
                weight = alice*choose(b,r)*choose(k-b,j-r)
                if weight:
                    column[a-i+r, b-r+i] += coeff*weight
    return {key: value for key,value in column.items() if value}


def check_recursion():
    count = 0
    for s,m,k in [(3,1,4),(3,3,3),(3,4,3),(4,4,5),(7,3,5)]:
        for h in range(1,min(m,k)+1):
            D = s+m+k-h-1
            for a,b in product(range(m+1),range(k+1)):
                via = defaultdict(Q)
                for key, value in swap_column(s-1,m,k,h,a,b).items():
                    via[key] += Q(D-m,D)*value
                # Separate Alice's last slot. Its mode is 1 with probability a/m.
                for marked, slots in [(1,a), (0,m-a)]:
                    if slots:
                        for (u,v), value in swap_column(s,m-1,k,h,a-marked,b).items():
                            via[u+marked,v] += Q(slots,D)*value
                assert {key:v for key,v in via.items() if v} == swap_column(s,m,k,h,a,b)
                count += 1
    return count


def extrapolation_spectra(m, e):
    """Scaled two-mode spectra at a fresh point, from a three-term recurrence."""
    k = m + e
    n = m + k
    rows = []
    for ell in range(m + 1):
        theta = m * k - ell * (n + 1 - ell)
        row = [1]
        previous = 0
        for j in range(m):
            numerator = ((theta - j * (n - 2*j)) * row[j]
                         - (m - j + 1) * (k - j + 1) * previous)
            following, remainder = divmod(numerator, (j + 1)**2)
            if remainder:
                raise ArithmeticError(('nonintegral spectral coefficient', m, k, ell, j))
            previous = row[j]
            row.append(following)
        rows.append(row)

    spectra = {}
    for h in range(1, m + 1):
        population = m + k + 1 - h
        scale = factorial(population) // factorial(population - m)
        weights = []
        for j in range(h, m + 1):
            quotient, remainder = divmod(scale, comb(population, j))
            if remainder:
                raise ArithmeticError(('nonintegral scale', m, k, h, j))
            weights.append((-1)**(j-h) * comb(j-1, h-1) * quotient)
        values = [sum(w*c for w, c in zip(weights, row[h:])) for row in rows]
        if values[0] != scale * acceptance(2, m, k, h):
            raise ArithmeticError(('reference probability mismatch', m, k, h))
        spectra[h] = values
    return spectra


def newton_certificate(bound):
    """All partner counts k >= m, using the degree-m Newton interpolation proof."""
    polynomials = coefficients = 0
    for m in range(1, bound+1):
        outside = 2*m + 1
        outside_basis = [comb(outside, r) for r in range(m+1)]
        comparison = extrapolation_spectra(m, outside)
        samples = {h: [] for h in range(1, m+1)}
        for e in range(m+1):
            k = m+e
            rows = spectral_rows(m,k)
            for h in range(1,m+1):
                D = m+k+1-h
                # times (D)_m, the denominator in each integer polynomial
                weights = [(-1)**(j-h) * choose(j-1,h-1) * factorial(j) *
                           (factorial(D-j)//factorial(D-m)) for j in range(h,m+1)]
                scaled = [sum(c*w for c,w in zip(row[h:],weights)) for row in rows]
                # At s=2, a rejected draw omits only marked items.
                p = 1-Q(choose(m,m+1-h),choose(D,m+1-h))
                if scaled[0] != p*(factorial(D)//factorial(D-m)):
                    raise ArithmeticError(('unaligned reference value', m, e, h))
                samples[h].append(scaled)
        for h, rows in samples.items():
            for ell in range(1,m+1):
                for sign in (-1,1):
                    differences = [row[0]+sign*row[ell] for row in rows]
                    polynomials += 1
                    reconstructed = 0
                    for degree in range(m+1):
                        coefficient = differences[0]
                        if coefficient < 0:
                            raise ArithmeticError(('negative Newton coefficient',
                                                   m,h,ell,sign,degree,coefficient))
                        reconstructed += outside_basis[degree] * coefficient
                        coefficients += 1
                        differences = [b-a for a,b in zip(differences,differences[1:])]
                    expected = comparison[h][0] + sign * comparison[h][ell]
                    if reconstructed != expected:
                        raise ArithmeticError(('extrapolation mismatch', m,h,ell,sign,outside))
    return polynomials, coefficients


def check_figure():
    with Path(__file__).with_name('figure1.csv').open(encoding='ascii', newline='') as stream:
        data = list(DictReader(stream))
    exact = spectrum(2, 4, 4, 2)
    assert [int(row['ell']) for row in data] == list(range(len(exact)))
    assert [Q(row['eigenvalue']) for row in data] == exact
    p = acceptance(2, 4, 4, 2)
    assert max(map(abs, exact)) == exact[0] == p == Q(31, 35)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run Python without -O so all assertions are checked.')
    n, ev, sufficient = grid()
    print(f'Exact grid: {n} thresholds, {ev} spectral components; '
          f'{sufficient} interior thresholds meet the sufficient condition.')
    sectors = [(2,3,3), (2,4,4), (2,3,5), (3,2,3), (3,3,3)]
    count = sum(fock_checks(*sector) for sector in sectors)
    print(f'Occupation-basis matrices: {count} projectors in {len(sectors)} sectors; '
          'every eigenvalue, multiplicity and aligned expectation agrees.')
    print(f'Mode recursion: {check_recursion()} operator columns agree entry by entry.')
    check_figure()
    auxiliary, physical = check_auxiliary()
    central, certified = check_central()
    print(f'Central-label formula: {central} exact comparisons, '
          f'{certified} satisfying the two sufficient inequalities.')
    print(f'Spin branching: {check_label_branching()} scalar recursions agree.')
    print(f'Auxiliary kernel: {auxiliary} exact spectral comparisons. '
          f'Second threshold beyond 64: {physical} physical spectral components.')
    print('Figure 1: all five rational eigenvalues agree with the data file.')
    polys, coeffs = newton_certificate(64)
    if (polys, coeffs) != (178880, 8831680):
        raise ArithmeticError(('incomplete certificate', polys, coeffs))
    print(f'Newton certificate for q <= 64: {polys} polynomials, '
          f'{coeffs} nonnegative integer coefficients.')
    print(f'Independent extrapolation: all {polys} polynomials agree at e = 2m + 1.')
