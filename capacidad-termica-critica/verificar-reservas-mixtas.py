"""Comprobaciones racionales de la recurrencia, la reserva y el muestreo."""

from fractions import Fraction as F
from itertools import product
from math import comb


def recurrencia_pauli(x):
    pesos = {(b, f): (1 + x) / 2 if (b, f) == (0, 0) else (1 - x) / 6
             for b, f in product(range(2), repeat=2)}
    resultado = {e: F(0) for e in pesos}
    for (b1, f1), (b2, f2) in product(pesos, repeat=2):
        # CNOT bilateral. Sólo se acepta bit cero en el par medido.
        if b1 == b2:
            resultado[b1, f1 ^ f2] += pesos[b1, f1] * pesos[b2, f2]
    p = sum(resultado.values())
    return p, 2 * resultado[0, 0] / p - 1


def comprobar_recurrencia():
    puntos = [F(j, 128) for j in range(129)]
    valores = []
    for x in puntos:
        p, y = recurrencia_pauli(x)
        assert p == (5 + 2*x + 2*x*x) / 9
        assert y == 3*x*(2 + x) / (5 + 2*x + 2*x*x)
        assert p >= F(5, 9) and y >= x
        valores.append(y)
    assert valores == sorted(valores)
    return len(puntos)


def comprobar_modos():
    cantidad = 0
    for total in range(1, 81):
        for tipo in range(total + 1):
            p = F(tipo, total)
            modo = comb(total, tipo) * p**tipo * (1-p)**(total-tipo)
            assert modo >= F(1, total + 1)
            for indice in (tipo - 1, tipo + 1):
                if 0 <= indice <= total:
                    vecino = comb(total, indice)*p**indice*(1-p)**(total-indice)
                    assert modo >= vecino
            cantidad += 1
    return cantidad


def comprobar_fallos():
    contador = 0
    for q in range(1, 64):
        a = F(q, 64)
        # (peso, éxito, reserva final disponible, dato Bell perfecto).
        ramas = [(1-a, False, False, False), (a*a, True, True, False),
                 (a*(1-a), True, False, True)]
        assert sum(w for w, *_ in ramas) == 1
        p = sum(w for w, ok, _, _ in ramas if ok)
        f = sum(w * (1 if bell else F(1, 2))
                for w, ok, _, bell in ramas if ok) / p
        reserva_exito = sum(w for w, ok, r, _ in ramas if ok and r) / p
        reserva_promedio = sum(w for w, _, r, _ in ramas if r)
        assert (p, f, reserva_exito, reserva_promedio) == (a, 1-a/2, a, a*a)
        assert p*(2*f-1) == a-reserva_promedio
        contador += 1
    return contador


def suma(a, b):
    return [[x + y for x, y in zip(fila, otra)] for fila, otra in zip(a, b)]


def escalar(factor, matriz):
    return [[factor * entrada for entrada in fila] for fila in matriz]


def multiplicar(a, b):
    columnas = list(zip(*b))
    return [[sum(x*y for x, y in zip(fila, columna)) for columna in columnas]
            for fila in a]


def traza(matriz):
    return sum(fila[i] for i, fila in enumerate(matriz))


def gamma(a, d):
    return [[a[(i//d)*d+j%d][(j//d)*d+i%d] for j in range(d*d)]
            for i in range(d*d)]


def comprobar_efectos():
    casos = 0
    for d in range(2, 7):
        n = d*d
        identidad = [[F(i == j) for j in range(n)] for i in range(n)]
        swap = [[F(i == (j % d)*d + j//d) for j in range(n)] for i in range(n)]
        phi = [[F(i//d == i%d and j//d == j%d, d) for j in range(n)]
               for i in range(n)]
        assert gamma(swap, d) == escalar(d, phi)
        assert gamma(phi, d) == escalar(F(1, d), swap)
        antisym = escalar(F(1, 2), suma(identidad, escalar(-1, swap)))
        sym = escalar(F(1, 2), suma(identidad, swap))
        sigma_a = escalar(F(2, d*(d-1)), antisym)
        efecto_a = escalar(F(1, d+1), suma(escalar(d, identidad), escalar(-1, swap)))
        assert traza(multiplicar(efecto_a, sigma_a)) == 1
        efecto_a_gamma = gamma(efecto_a, d)
        proy_complemento = suma(identidad, escalar(-1, phi))
        assert efecto_a_gamma == escalar(F(d, d+1), proy_complemento)
        assert not any(any(fila) for fila in multiplicar(efecto_a_gamma, phi))
        negativo_a = escalar(F(-1, d), phi)
        positivo_a = escalar(F(1, d*(d-1)), proy_complemento)
        assert gamma(sigma_a, d) == suma(positivo_a, negativo_a)

        efecto_i = escalar(F(1, d+1), suma(identidad, escalar(d, phi)))
        efecto_i_gamma = gamma(efecto_i, d)
        assert efecto_i_gamma == escalar(F(2, d+1), sym)
        assert not any(any(fila) for fila in multiplicar(efecto_i_gamma, antisym))
        for fidelidad in (F(d+1, 2*d), F(19, 20), F(1)):
            iso = suma(escalar(fidelidad, phi),
                       escalar((1-fidelidad)/(d*d-1), proy_complemento))
            assert traza(multiplicar(efecto_i, iso)) == (1+d*fidelidad)/(d+1)
            assert traza(multiplicar(gamma(iso, d), antisym)) < 0
            casos += 1
    return casos


def comprobar_costo():
    casos = 0
    for m, g, tasa in product(range(30), (F(1, 10), F(1, 4), F(3, 4)),
                               (F(1, 10), F(3, 13), F(1, 2))):
        real = 2 * (m+1) / tasa
        k = -(-real.numerator // real.denominator)
        epsilon = g*tasa / (12*(m+1))
        assert k*epsilon <= g/4 and tasa - F(m, k) >= tasa/2
        casos += 1
    for p, eta in product((F(j, 20) for j in range(1, 21)),
                           (F(0), F(1, 100), F(1, 20), F(1, 8))):
        q = min(F(1), (1+eta)*p)
        assert p/q >= 1/(1+eta)
        assert 0 <= 1-(1-eta)*p/q <= 2*eta
        casos += 1
    for dimension in (2, 4, 8, 16, 32, 64, 128, 256, 512):
        ruido = F(2*dimension-1, dimension*dimension-1)
        assert ruido <= F(3, dimension)
        a = F(27, dimension)
        if a <= 1:
            assert a/(a+ruido) >= F(9, 10)
        casos += 1
    return casos


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Ejecuta el verificador sin -O para conservar las comprobaciones.")
    print(f"Recurrencia de Pauli {comprobar_recurrencia()} valores")
    print(f"Modos binomiales {comprobar_modos()}")
    print(f"Ramas de fracaso con reserva mixta {comprobar_fallos()}")
    print(f"Efectos de reserva y retorno {comprobar_efectos()}")
    print(f"Balances, banderas y proyecciones {comprobar_costo()}")
