"""Numerical and interval checks for the optical Bell-error bounds.

The proofs hold for infinite Fock spaces. These finite tests exercise their
matrix inequalities, the optical noise densities, and two operating points.
Only NumPy and the Python standard library are required.
"""
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
from itertools import product
from math import comb, erfc, exp, expm1, factorial, fsum, log, pi, sqrt

import numpy as np


def gamma_tail_interval(shape, x):
    """Outward rounded survival probability for an integer shape."""
    bounds = []
    for mode in (ROUND_FLOOR, ROUND_CEILING):
        with localcontext() as ctx:
            ctx.prec = 75
            ctx.rounding = mode
            term = total = Decimal(1)
            for k in range(1, shape):
                term = term * x / k
                total += term
            # Decimal.exp is correctly rounded to nearest, independent of mode.
            factor = (-x).exp()
            factor = factor.next_minus() if mode == ROUND_FLOOR else factor.next_plus()
            bounds.append(total * factor)
    return bounds


def certify_required_uses():
    n = 258
    t = Decimal("0.99")
    e = Decimal("0.0001")
    lower_quantile = Decimal("322.05418")
    assert gamma_tail_interval(n, lower_quantile)[0] > e
    hot_tail = gamma_tail_interval(n, t * t * lower_quantile)[1]
    scale = 2 * Fraction(100, 99) ** n
    upper = Fraction(hot_tail) * scale
    assert upper < Fraction(99716, 10_000_000)
    print(f"{n} uses: weighted Bell advantage < {float(upper):.9f}.")


def complex_matrix(rng, width):
    mat = rng.normal(size=(2, width)) + 1j * rng.normal(size=(2, width))
    return mat / np.linalg.norm(mat, 2)


BELL = np.array([[1, 0, 0, 1], [1, 0, 0, -1], [0, 1, 1, 0],
                 [0, 1, -1, 0]], dtype=complex) / sqrt(2)


def filter_comparison():
    rng = np.random.default_rng(17843)
    checks = 0
    for modes, cutoff in ((1, 5), (2, 3), (3, 2)):
        levels = np.array([sum(x) for x in product(range(cutoff + 1), repeat=modes)])
        for lam in (.003, .09, .22):
            coeff = (1 - lam**2)**(modes/2) * lam**levels
            for weight in (1, 2.8, 8):
                reference = np.where(levels == 0, 1, weight * lam**levels)
                factor = 2 * (1 - lam**2)**modes / weight
                for _ in range(25):
                    left, right = [complex_matrix(rng, len(levels)) for _ in range(2)]
                    mat = (left * coeff) @ right.T
                    captured = mat.flatten()
                    w = 2 * np.abs(BELL.conj() @ captured)**2 - np.vdot(captured, captured).real
                    determinant = 2 * abs(np.linalg.det(mat))
                    assert max(w) <= determinant + 1e-13
                    local = [(a * reference) @ a.conj().T for a in (left, right)]
                    errors = np.diag(BELL.conj() @ np.kron(*local) @ BELL.T).real
                    assert determinant <= factor * min(errors) + 1e-13
                    checks += 1
                # Projection onto the vacuum and a single occupied mode
                # saturates the comparison if the simulation states are supplied.
                j = np.flatnonzero(levels == 1)[0]
                assert abs(2 * coeff[0] * coeff[j] - factor * reference[j]) < 1e-13
    print(f"{checks} complex filter pairs and 27 saturating simulator projections checked.")


def displacement_table(s, cutoff):
    """Squared Fock displacement elements divided by the vacuum density."""
    table = np.empty((cutoff + 1, cutoff + 1))
    for i in range(cutoff + 1):
        for j in range(i, cutoff + 1):
            order = j - i
            laguerre = fsum((-s)**k * comb(j, i-k) / factorial(k) for k in range(i+1))
            v = (factorial(i) / factorial(j)) * s**order * laguerre**2
            table[i, j] = table[j, i] = v
    return table


def radial_density_checks():
    checked = 0
    for coords in ((.2,), (1.5,), (3.4,), (.1, .7), (.4, 1.8)):
        n, cutoff = len(coords), 18
        levels = np.array([sum(x) for x in product(range(cutoff+1), repeat=n)])
        table = displacement_table(coords[0], cutoff)
        if n == 2:
            table = np.kron(table, displacement_table(coords[1], cutoff))
        for lam in (.013, .073, .141):
            delta = 2 * lam / (1 + lam)
            for a in (1, 2, 5):
                b = np.where(levels == 0, 1, a * lam**levels)
                direct = b @ table @ b
                s = sum(coords)
                analytic = ((1-a)**2 + 2*a*(1-a)*exp(lam*s)
                            + a*a*(1-lam*lam)**(-n)*exp(delta*s))
                assert abs(direct-analytic) < 3e-10 * max(analytic, 1)
                checked += 1
    print(f"{checked} radial densities checked from Fock displacement matrices.")


def packet_overlap(k):
    # v = |s| z/t. The tail beyond 64 has negligible absolute mass.
    end = min(k, 64.0)
    panels = 2048
    step = end / panels
    def integrand(v):
        return exp(-v-v*v/(4*k))
    total = integrand(0) + integrand(end)
    total += 4 * fsum(integrand(j*step) for j in range(1,panels,2))
    total += 2 * fsum(integrand(j*step) for j in range(2,panels,2))
    return total * step / (3*sqrt(pi*k))


def log_packet_error(k):
    return -k - log(2) + log(packet_overlap(k))


def packet_lower(t, limit):
    """Returns W/E at the large-spacing solution of E=exp(-limit)."""
    lo, hi = 1., max(3., 2*limit)
    for _ in range(65):
        mid = (lo + hi)/2
        if log_packet_error(mid) > -limit:
            lo = mid
        else:
            hi = mid
    k = (lo+hi)/2
    return 2 * expm1((1-t)*(1+t)*k), k


def one_mode_upper(t, limit):
    """Returns the analytic upper bound divided by the requested error."""
    delta = 1-t
    lam = delta/(1+t)
    r = t*limit
    inc = (expm1(lam*r)+lam)/(1-lam)
    difference = exp(2*lam*r)*(-expm1(-lam*delta*r))/(1-lam)**2
    curvature = inc**2 - difference
    assert curvature > 0
    a = min((1+lam)/lam, max(1, 1/sqrt(curvature)))
    return 2*(1-lam**2)*exp(delta*limit)*(1/a+2*inc+a*curvature)


def check_packet_operators():
    checked = 0
    for t in (.83, .96, .99):
        for k in (2., 4.5, 9., 14.):
            z = sqrt(2*t*k)
            g = lambda y: exp(-y*y/(2*t))/sqrt(2*pi*t)
            c, ell = exp(-t*z*z/2), exp(-k)
            for s in (-.4*z, -.12*z, 0, .28*z):
                block = np.diag([g(s),g(s+z),g(s-z),g(s)]).astype(float)/2
                block[0,3] = block[3,0] = c*g(s)/2
                v = exp(-abs(s)*z/t/2)
                diag = np.kron([1, v], [v, 1]) if s>=0 else np.kron([v, 1],[1, v])
                output = diag[:,None] * block * diag[None,:]
                bell = np.diag(BELL @ output @ BELL.T).real
                expected = g(s)*v*v*np.array([1+c,1-c,ell,ell])/2
                assert np.allclose(bell, expected, rtol=1e-12, atol=1e-15)
                checked += 1
            integral = exp(k) * (erfc(sqrt(k)) - erfc(1.5*sqrt(k)))
            assert abs(integral - packet_overlap(k)) < 4e-9
    print(f"{checked} optical filters and 12 closed Gaussian integrals checked.")


def check_adaptive_optical_example():
    # Send vacuum first and continue only at count zero. The next source
    # entangles the reference with Fock levels 0 and 1, retaining these
    # same two levels at the receiver. Both probabilities include failures.
    for t in (.81, .9, .97, .995):
        lam = (1-t)/(1+t)
        weighted = (1-t)/(1+t)**3
        def error(noise):
            return noise/(2*(1+noise)**3)
        for q in (lam,.2,.3):
            temp = (1+q)/(1-q)
            coeff = 2*lam/q*((1-lam*lam)/(1-q)**2)**2
            assert weighted <= coeff * error(temp)
        for a in (1,1.5,4):
            value = (1-a)**2*error(1.)
            value += 2*a*(1-a)*(1-lam)**-2*error(1/(1-lam))
            value += a*a*(1-lam)**-4*error(1/t)
            assert weighted <= 2*(1-lam*lam)**2*value/a
    print("24 comparisons checked on a two-use optical protocol with feedback.")


def check_collective_outputs():
    marginals = projections = 0
    for m in (2,3,5,7):
        for lam in (.01,.12,.33):
            dimension = 2**m
            state = np.zeros((dimension,dimension))
            state[0,0] = 1
            for j in range(m):
                state[2**j,2**j] = lam
            state /= np.linalg.norm(state)
            tensor = state.reshape((2,)*(2*m))
            for j in range(m):
                kept = np.moveaxis(tensor, (j,m+j), (0,1)).reshape(4,-1)
                marginal = kept @ kept.T
                bell = np.diag(BELL @ marginal @ BELL.T).real
                assert abs(2*bell[0]-1 - 2*lam/(1+m*lam**2)) < 4e-15
                assert abs(bell[2])+abs(bell[3]) < 1e-15
                marginals += 1
    for g in (Fraction(3,2),Fraction(19,10),Fraction(199,100)):
        eta = 1/g
        for m in range(1,5):
            for word in product(range(4), repeat=m):
                all_zero, one = Fraction(1), Fraction(0)
                for k in word:
                    lost_to_zero = (1-eta)**k
                    lost_to_one = k*eta*(1-eta)**(k-1) if k else Fraction(0)
                    vac = lost_to_zero/g
                    first = (lost_to_zero*(g-1) + lost_to_one)/g**2
                    all_zero,one = all_zero*vac, one*vac + all_zero*first
                assert all_zero+one <= (1+m*(g-1)/g)/g**m <= (m+1)/g**m
                projections += 1
    print(f"{marginals} correlated output marginals and {projections} rational optical projections checked.")


def check_flagged_source_simulation():
    classes = {"raw": 0, "amplified": 0, "ideal": 0}
    for delta in (Fraction(1,500),Fraction(1,40)):
        for x in map(Fraction,("1/4000","1/1000","1/200","1/50","1/8","2/5")):
            for i in range(1,23):
                for j in range(1,24-i):
                    errors = [(1-x)*k/48 for k in (i,j,24-i-j)]
                    target = [(1+x)/2,*errors]
                    b = min(errors)
                    r = x/b
                    if r <= Fraction(1,4):
                        y = max(delta,r)
                        theta = x/y
                        resource = [(1+y)/2,*[(1-y)/6]*3]
                        classes["raw" if r <= delta else "amplified"] += 1
                        assert theta <= b
                    else:
                        theta, resource = x, [1,0,0,0]
                        classes["ideal"] += 1
                        assert b*r <= 4**7 * b*r**8
                    residual = [(s-theta*v)/(1-theta) for s,v in zip(target,resource)]
                    assert sum(residual)==1 and min(residual)>=0 and max(residual)==Fraction(1,2)
                    assert [theta*v+(1-theta)*w for v,w in zip(resource,residual)]==target
    # Reproduce the recurrence from the four input Bell probabilities.
    for j in range(1,251):
        x = Fraction(j,1000)
        target, b = (1+x)/2,(1-x)/6
        success = (target+b)**2 + 4*b*b
        upgraded = 2*(target*target+b*b)/success-1
        assert success == (5+2*x+2*x*x)/9 >= Fraction(5,9)
        assert upgraded == 3*x*(2+x)/(5+2*x+2*x*x)
        assert upgraded >= Fraction(6,5)*x
    assert all(c>0 for c in classes.values())
    print(f"{sum(classes.values())} exact flagged-state decompositions across {classes}; "
          "250 exact recurrence comparisons.")


def main():
    filter_comparison()
    radial_density_checks()
    check_packet_operators()
    check_adaptive_optical_example()
    check_collective_outputs()
    check_flagged_source_simulation()
    certify_required_uses()
    for t, e in ((.99,1e-4),(.999,1e-5),(.9999,1e-8)):
        limit = -log(e)
        lower, k = packet_lower(t, limit)
        upper = one_mode_upper(t, limit)
        assert lower < upper
        print(f"noise {t:g}, error {e:g}: {e*lower:.9g} <= W <= {e*upper:.9g}, k={k:.6f}")
    for limit in (25, 100, 400, 1000):
        delta = limit**-2
        low, _ = packet_lower(1-delta, limit)
        high = one_mode_upper(1-delta, limit)
        assert low/(4*delta*limit) < 1.03 and high/(4*delta*limit)>0.99
        if limit == 1000:
            assert low/(4*delta*limit) > .99 and high/(4*delta*limit)<1.01
        print(f"L={limit}: normalized lower {low/(delta*limit):.6f}, upper {high/(delta*limit):.6f}")


if __name__ == "__main__":
    main()
