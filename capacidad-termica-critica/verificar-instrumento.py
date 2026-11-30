"""Identidades exactas del instrumento separable y aproximaciones de sus tasas.

Python 3.10 o posterior, exclusivamente biblioteca estándar.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, erfc, exp, fsum, log1p, log2

C = F(7, 2)
K = 24


@lru_cache(None)
def binomial(n, q):
    return tuple(comb(n, j) * q**j * (1 - q)**(n - j) for j in range(n + 1))


def cola(n, q, corte):
    return sum(binomial(n, q)[max(0, corte):], F(0))


def coeficiente(n, d, p, corte):
    return (C * cola(d, 1 - 2*p, corte)
            + (1 + p)**(n - d) * (1 - 2*p)**d * (d >= corte))


def directo(n, d, p, corte):
    r = (1 - 2*p) / (1 - p)
    return sum(comb(d, j) * comb(n - d, h)
               * p**(j + h) * (1 - p)**(n - j - h)
               * (C + 2**h * (-1)**j) * cola(d - j, r, corte)
               for j in range(d + 1) for h in range(n - d + 1))


def efecto_bell(n, k, p, corte):
    """k pares Phi. Los otros n-k son ortogonales al objetivo."""
    r = (1 - 2*p) / (1 - p)
    return sum(comb(k, h) * comb(n - k, j)
               * p**(j + h) * (1 - p)**(n - j - h)
               * (C + (2**h if j == 0 else 0))
               * cola(n - k - j, 2*r/3, corte)
               for h in range(k + 1) for j in range(n - k + 1))


def bloque(t, h):
    d = 2**t
    a = F(d*d - 1, d - 2)
    # La componente uniforme ortogonal a Phi tiene traza de éxito 2d-1
    # y traza de Bell lógico d/2-1 después de retirar Phi.
    exito = h + (1 - h)*F(2*d - 1, d*d - 1)
    bell = h + (1 - h)*F(d//2 - 1, d*d - 1)
    assert a * exito == F(2*d - 1, d - 2) + d*h
    assert a * (2*bell - exito) == F(d + 1, d - 2) * (d*h - 1)
    assert C >= F(2*d - 1, d - 2)


def exacto(m, x):
    n, p = m*m, F(1, m)
    r, corte = (1 - 2*p)/(1 - p), (n + 2)//3 - m
    s, v = (1 - 2*p)*(1 - x)/3, 1 + x
    es, w = F(0), F(0)
    for t, pt in enumerate(binomial(n, p)):
        b = cola(n - t, r*(1 - x)/3, corte)
        es += pt*b*(C + v**t)
        if t >= 2:
            w += pt*b*F(2**t + 1, 2**t - 2)*(v**t - 1)
    a = cola(n, s, corte)
    b = (1 + p*x)**n * cola(n, s/(1 + p*x), corte)
    assert es == C*a + b
    assert w >= b - a - x*n*p*(1 - p)**(n - 1)
    assert 0 <= (es + w)/2 <= es <= K
    if x == 0:
        assert w == 0
    return es/K, (es + w)/(2*es)


def cola_numerica(n, q, corte):
    """Suma probabilidades relativas al modo, sin restar colas pequeñas."""
    if corte <= 0:
        return 1.0
    if corte > n or q == 0:
        return 0.0
    if q == 1:
        return 1.0
    modo = int((n + 1)*q)
    masa = [1.0]
    aceptada = [1.0] if modo >= corte else []
    for sentido in (-1, 1):
        k, w = modo, 1.0
        while (sentido < 0 and k > 0) or (sentido > 0 and k < n):
            if sentido < 0:
                w *= k*(1-q)/((n-k+1)*q)
            else:
                w *= (n-k)*q/((k+1)*(1-q))
            k += sentido
            masa.append(w)
            if k >= corte:
                aceptada.append(w)
            if w < 1e-23:
                break
    return fsum(aceptada)/fsum(masa)


def limite():
    a, v = erfc(1.0)/2, exp(3)
    prob, fid = a * (float(C) + v)/K, (1 + (v - 1)/(float(C) + v))/2
    hashing = 1 + .9*log2(.9) + .1*log2(.1/3)
    return prob, fid, hashing, prob*(1 + fid*log2(fid)
                                      + (1-fid)*log2((1-fid)/3))/243


def tabla(m):
    n, p, x = m*m, 1/m, 3/m
    corte = (n + 2)//3 - m
    s = (1 - 2*p)*(1-x)/3
    a = cola_numerica(n, s, corte)
    b = exp(n*log1p(p*x))*cola_numerica(n, s/(1+p*x), corte)
    exito = (float(C)*a + b)/K
    # Aporte exacto de t>=2 >= su versión sin el factor (2^t+1)/(2^t-2).
    resta = x*n*p*exp((n-1)*log1p(-p))
    fidelidad_min = (1 + (b - a - resta)/(K*exito))/2
    return exito, fidelidad_min


def verificar():
    pruebas = 0
    for t in range(2, 11):
        for h in (F(0), F(1, 2**t), F(1, 3), F(1)):
            bloque(t, h)
    for n, m in [(4, 4), (9, 3), (12, 4), (16, 4)]:
        p = F(1, m)
        for corte in {0, 1, (n + 2)//3, (n + 2)//3 - 1, n - 1}:
            cs = [coeficiente(n, d, p, corte) for d in range(n + 1)]
            for d, cd in enumerate(cs):
                assert cd == directo(n, d, p, corte)
                pruebas += 1
            for k in range(n + 1):
                assert efecto_bell(n, k, p, corte) == sum(
                    s*c for s, c in zip(binomial(n-k, F(2, 3)), cs))
                pruebas += 1
    for m in range(3, 9):
        n = m*m
        corte = (n + 2)//3 - m
        assert all(0 <= coeficiente(n, d, F(1, m), corte) <= K for d in range(n+1))
    for m in (4, 5, 6, 7):
        for x in (F(0), F(1, 11), F(3, m)):
            p, f = exacto(m, x)
            if x == F(3, m):
                pf, fmin = tabla(m)
                assert abs(pf-float(p)) < 5e-14 and fmin <= float(f) + 1e-13
    print(f'{pruebas} comparaciones racionales de operadores, más controles de qubit y tasas.')
    print(' m         P(éxito)        cota inferior F (numérica)')
    for m in (8, 16, 64, 256, 1024, 4096):
        print('%4d     %.10f       %.10f' % (m, *tabla(m)))
    print('Límites P, F, hashing(0.9), coeficiente óptico SEP de esta construcción')
    print('%.10f  %.10f  %.10f  %.10f' % limite())


if __name__ == '__main__':
    verificar()
