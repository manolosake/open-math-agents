#!/usr/bin/env python3
"""Verificación exacta de Sectores y comunicación. Python 3.9+ sin paquetes externos."""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb, factorial


def dimension(modes, photons):
    return 0 if photons < 0 else comb(modes + photons - 1, photons)


def falling(n, j):
    return factorial(n) // factorial(n - j) if 0 <= j <= n else 0


def marginal_from_spectrum(d, m, r, u):
    """Traza de C1 en los proyectores con espectro K4--K7 de Barber y Pirandola."""
    a = d + m + r - 1
    norm = Q(0)
    coupling = Q(0)
    for h in range(min(m, r) + 1):
        multiplicity = (dimension(d, m-h) * dimension(d, r-h)
                        - dimension(d, m-h-1) * dimension(d, r-h-1))
        eigenweight = sum(comb(h,j)*comb(a-h,j)*(1+u)**j for j in range(h+1))
        mass = multiplicity * eigenweight
        norm += mass
        coupling += h*(a-h)*mass
    return coupling/(norm*m*r) - 1


def marginal_from_weights(d, m, r, u):
    a = d + m + r - 1
    weights = [Q(falling(m,j)*falling(r,j), factorial(j)*falling(a,j))*u**j
               for j in range(min(m,r)+1)]
    mean = sum(j*w for j,w in enumerate(weights))/sum(weights)
    return Q(d-1,m*r) * mean


def collective_target(d, m, r, t, u):
    """Comparación del momento de t parejas por espectro y por ocupaciones."""
    a = d+m+r-1
    norm = Q(0)
    eigenmean = Q(0)
    q = min(m,r)
    for h in range(q+1):
        rank = (dimension(d,m-h)*dimension(d,r-h)
                - dimension(d,m-h-1)*dimension(d,r-h-1))
        mass = rank*sum(comb(h,j)*comb(a-h,j)*(1+u)**j for j in range(h+1))
        norm += mass
        eigenmean += mass*falling(h,t)*falling(a-h,t)
    target = eigenmean/(norm*falling(m,t)*falling(r,t))
    weights = [Q(falling(m,j)*falling(r,j),factorial(j)*falling(a,j))*u**j
               for j in range(q+1)]
    overlap = 0
    for i in range(t+1):
        moment = sum(falling(j,i)*w for j,w in enumerate(weights))/sum(weights)
        overlap += (comb(d+i-2,i)*falling(t,i)*moment
                    / (falling(m,i)*falling(r,i)))
    assert target == overlap
    assert 1 <= target <= (1+u)**t


def number_law(d, m, r, gain, trans):
    """Pérdida binomial seguida de amplificación ideal en d modos."""
    return sum(comb(m,l)*trans**l*(1-trans)**(m-l)
               * comb(d+r-1,r-l)*(gain-1)**(r-l)/gain**(d+r)
               for l in range(min(m,r)+1))


def one_signal(d, r, delta, eta):
    v = eta*(1-delta)
    gain = 1+v
    trans = eta/gain
    z = (1-delta)*(1-eta*delta)
    p = dimension(d,r)*v**r/gain**(d+r)*(1-trans)*(1+r/(d*z))
    assert p == number_law(d,1,r,gain,trans)
    if r:
        x = (d-1)*(1-z)/(d*z+r)
        assert x == marginal_from_spectrum(d,1,r,1/z-1)
        a = Q(r,d+r-1)
        f = a*(1+x)
        chi2 = (f-a)**2/(a*(1-a))
        assert chi2 == r*(d-1)*(1-z)**2/(d*z+r)**2
        assert chi2 <= (d-1)*(1-z)**2/(4*d*z)
    return p


def saturating_fidelity(d, copies):
    """Suma de los vectores v_i en base producto, con su factor común eliminado."""
    ground = (0,)*(copies+1)
    amplitudes = {ground: copies}
    for i in range(copies):
        for a in range(1,d):
            indices = [0]*(copies+1)
            indices[0] = indices[1+i] = a
            amplitudes[tuple(indices)] = 1
    norm = sum(x*x for x in amplitudes.values())
    for i in range(1,copies+1):
        contracted = defaultdict(int)
        for state,weight in amplitudes.items():
            if state[0] == state[i]:
                contracted[state[1:i]+state[i+1:]] += weight
        value = Q(sum(x*x for x in contracted.values()), d*norm)
        assert value == Q(1,d)+(1-Q(1,d))/copies
    return value


def check_parity(a):
    """Construcción por ocupaciones de la rama local par-par para dos fotones."""
    sector = [(i,j) for i in range(3) for j in range(3)]
    even = [(i,j) for i,j in sector if i%2 == 0 and j%2 == 0]
    def diagonal(i,j):
        c1 = i*j+(2-i)*(2-j)
        c2 = 4 if i == j else 0
        return 1+a*c1+a*a*c2/4
    full_trace = sum(diagonal(i,j) for i,j in sector)
    branch_trace = sum(diagonal(i,j) for i,j in even)
    bell_weight = (diagonal(0,0)+diagonal(2,2)+2*a*a)/2
    assert full_trace == 9+18*a+3*a*a
    assert branch_trace == 4+8*a+2*a*a
    assert 2*bell_weight/branch_trace-1 == 2*(a*a-1)/branch_trace
    if a == 1:
        p_number = number_law(2,2,2,Q(2),Q(1,2))
        assert p_number == Q(5,32)
        assert p_number*branch_trace/full_trace == Q(7,96)


def main():
    if not __debug__:
        raise RuntimeError("Las verificaciones requieren ejecutar sin -O.")
    count = 0
    for d in (2,3,4,7,11):
        for m in range(1,9):
            for r in range(1,10):
                a = d+m+r-1
                for u in (Q(0),Q(1,64),Q(1,5),Q(2)):
                    x = marginal_from_weights(d,m,r,u)
                    assert x == marginal_from_spectrum(d,m,r,u)
                    assert (d-1)*u/(a+u*(m+r)) <= x <= (d-1)*u/a
                    assert min(m,r)*x*x/(d*(d-1)) <= u*u/(8*d)
                    count += 1
    print(f"{count} comparaciones exactas de la reducción local con el espectro.")
    joint = 0
    for d in (2,3,7):
        for m in range(1,7):
            for r in range(1,8):
                for t in range(1,min(m,r)+1):
                    for u in (Q(1,16),Q(1,3)):
                        collective_target(d,m,r,t,u)
                        joint += 1
    print(f"{joint} objetivos conjuntos simétricos verificados por dos fórmulas.")
    counts = 0
    for d in (2,3,5,9):
        for eta in (Q(1,4),Q(1,2),Q(1)):
            for delta in (Q(0),Q(1,100),Q(1,8)):
                for r in range(12):
                    one_signal(d,r,delta,eta)
                    counts += 1
    assert one_signal(2,1,Q(0),Q(1,2)) == Q(8,27)
    assert one_signal(2,2,Q(0),Q(1,2)) == Q(16,81)
    print(f"{counts} probabilidades exactas por dos preparaciones equivalentes.")
    for d in range(2,6):
        for k in range(1,12):
            for bits in range(5):
                groups = min(2**bits,k)
                sizes = [k//groups+(i < k%groups) for i in range(groups)]
                f = sum(Q(size,k)*saturating_fidelity(d,size) for size in sizes)
                assert f == Q(1,d)+(1-Q(1,d))*Q(groups,k)
    print("220 particiones con igualdad en la cota abstracta de fidelidad.")
    for a in (Q(1),Q(64,63),Q(6,5),Q(15,4)):
        check_parity(a)
    print("Cuatro sectores de paridad verificados directamente en la base de ocupación.")
    print("Factor para las envolventes inferiores de dos ramas:",
          f"{1 + 2/3*(3/4)**(19/5):.12f}")


if __name__ == "__main__":
    main()
