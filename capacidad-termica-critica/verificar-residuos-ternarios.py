"""Comprueba el espacio tangente y contrasta las cotas de la fuente ternaria."""

from itertools import combinations, combinations_with_replacement, product
from math import pi, sqrt

import numpy as np


def rango_residuos_primos(filas, primo):
    """Rango exacto tras reducir una matriz entera módulo primo."""
    pivotes = {}
    for fila in filas:
        reducida = [valor % primo for valor in fila]
        for columna, valor in enumerate(reducida):
            if not valor:
                continue
            if columna not in pivotes:
                inverso = pow(valor, -1, primo)
                pivotes[columna] = [(x * inverso) % primo for x in reducida]
                break
            for k, coeficiente in enumerate(pivotes[columna][columna:], columna):
                reducida[k] = (reducida[k] - valor * coeficiente) % primo
    return len(pivotes)


def span_tangente():
    sim = tuple(combinations_with_replacement(range(3), 2))
    anti = tuple(combinations(range(3), 2))
    # Usamos enteros gaussianos pequeños, representados exactamente en complex.
    # Las coordenadas de cada producto tienen módulo menor que cuatro.
    candidatos = []
    for u in product((0, 1, -1, 1j), repeat=3):
        for j, fase in product(range(3), (1, 1j)):
            v = tuple(fase * (k == j) for k in range(3))
            fila = []
            for (r, s), (a, b) in product(anti, sim):
                coef = (v[r]*u[s] - v[s]*u[r]) * (u[a]*u[b]).conjugate()
                fila.extend((int(coef.real), int(coef.imag)))
            candidatos.append(fila)
    rango = rango_residuos_primos(candidatos, 101)
    assert rango == 2 * len(sim) * len(anti)
    print("Rango del bloque cruzado certificado módulo 101:", rango)


def mapa_residuos(h, t, corte):
    x = np.arange(-corte, corte+1)
    pesos = np.exp((-pi/3+t*h*h/2)*x*x)/8
    alice = pesos * np.exp(2j*pi*np.arange(3)[:, None]*x/3)
    bob = pesos * (x % 3 == np.arange(3)[:, None])
    return x, alice, bob


def preparar(h, t, corte, ruido=None):
    x, alice, bob = mapa_residuos(h, t, corte)
    ruido = t if ruido is None else ruido
    a, k = (v.ravel() for v in np.meshgrid(x, x, indexing="ij"))
    fase = (a*k)[:, None] - a*k
    distancia = (a[:, None]-a)**2 + (k[:, None]-k)**2
    matriz = np.exp(-h*h*(ruido*distancia/2 + 1j*fase))
    mapa = np.kron(alice, bob)
    filtrado = mapa @ matriz @ mapa.conj().T
    filtrado = (filtrado + filtrado.conj().T)/2
    return filtrado/np.trace(filtrado).real


def bases_paridad():
    e = np.eye(9)
    anti = [(e[3*r+s]-e[3*s+r])/sqrt(2) for r, s in combinations(range(3), 2)]
    sim = [e[4*r] for r in range(3)]
    sim += [(e[3*r+s]+e[3*s+r])/sqrt(2) for r, s in combinations(range(3), 2)]
    return np.stack(sim, axis=1), np.stack(anti, axis=1)


def comprobar_bloques():
    sim, anti = bases_paridad()

    def bloques(rho):
        p = rho.reshape(3, 3, 3, 3).transpose(0, 3, 2, 1).reshape(9, 9)
        return sim.T @ p @ sim, anti.T @ p @ anti, anti.T @ p @ sim

    delta = 1e-3
    for h in (.30, .45, .60):
        borde = preparar(h, 1, 8)
        real = preparar(h, 1-delta, 8)
        bloque_s, bloque_a, cruzado = bloques(borde)
        minimo_s = np.linalg.eigvalsh(bloque_s)[0]
        assert minimo_s > 0
        assert np.linalg.norm(bloque_a) + np.linalg.norm(cruzado) < 1e-12
        _, bloque_a, cruzado = bloques(real)
        minimo_neg = np.linalg.eigvalsh(-bloque_a/delta)[0]
        assert minimo_neg > 0
        print(
            f"H={h:.2f}, mínimo simétrico={minimo_s:.8g}, "
            f"mínimo de -bloque antisimétrico/δ={minimo_neg:.8g}, "
            f"norma del bloque cruzado/δ={np.linalg.norm(cruzado)/delta:.8g}"
        )


def comparar_filtros_estrechos():
    delta = 1e-2
    valores = []
    for h in (.40, .20, .10, .05):
        estado = preparar(h, 1-delta, 8)
        referencia = preparar(h, 1-delta, 8, ruido=1)
        espectro, base = np.linalg.eigh(referencia)
        assert espectro[0] > 0
        diferencia = base.conj().T @ (estado-referencia) @ base
        conjugada = diferencia/(espectro[:, None]*espectro[None, :])**.25
        chi2 = np.linalg.norm(conjugada)**2
        valores.append(chi2)
        print(f"H={h:.2f}, chi cuadrado sándwich/(δH)^2={chi2/(delta*h)**2:.8g}")
    assert all(a > b > 0 for a, b in zip(valores, valores[1:]))


if __name__ == "__main__":
    span_tangente()
    comprobar_bloques()
    comparar_filtros_estrechos()
