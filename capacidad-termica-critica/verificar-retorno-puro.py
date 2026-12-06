"""Controles exactos del muestreo y de la desigualdad de fidelidad."""

from fractions import Fraction as F
from itertools import permutations, product
from math import prod


def identidad(d):
    return [[F(i == j) for j in range(d)] for i in range(d)]


def diagonal(valores):
    return [[F(valor if i == j else 0) for j in range(len(valores))]
            for i, valor in enumerate(valores)]


def transpuesta(matriz):
    return list(map(list, zip(*matriz)))


def multiplicar(a, b):
    return [[sum(x * y for x, y in zip(fila, columna)) for columna in zip(*b)]
            for fila in a]


def escalar(c, matriz):
    return [[c * entrada for entrada in fila] for fila in matriz]


def traza(matriz):
    return sum(matriz[i][i] for i in range(len(matriz)))


def tensor(a, b):
    return [[x * y for x in fila_a for y in fila_b] for fila_a in a for fila_b in b]


def determinante(matriz):
    d = len(matriz)
    valor = F(0)
    for permutacion in permutations(range(d)):
        inversiones = sum(permutacion[i] > permutacion[j]
                          for j in range(d) for i in range(j))
        valor += (-1)**inversiones * prod(matriz[i][j] for i, j in enumerate(permutacion))
    return valor


def inversa(matriz):
    d = len(matriz)
    filas = [list(map(F, fila)) + identidad(d)[i] for i, fila in enumerate(matriz)]
    for i in range(d):
        j = next(j for j in range(i, d) if filas[j][i] != 0)
        filas[i], filas[j] = filas[j], filas[i]
        pivote = filas[i][i]
        filas[i] = [entrada / pivote for entrada in filas[i]]
        for j in range(d):
            if j != i:
                factor = filas[j][i]
                filas[j] = [a - factor * b for a, b in zip(filas[j], filas[i])]
    return [fila[d:] for fila in filas]


def matriz_pura(diag):
    d = len(diag)
    vector = [[diag[i] if i == j else F(0)] for i in range(d) for j in range(d)]
    norma = sum(c**2 for c in diag)
    return escalar(1 / norma, multiplicar(vector, transpuesta(vector)))


def salida(filtro, estado):
    return multiplicar(multiplicar(filtro, estado), transpuesta(filtro))


def contraction(matriz):
    total = sum(abs(x) for fila in matriz for x in fila)
    return escalar(1 / (1 + total), matriz)


def verificar_rama(original, devuelto, izquierda):
    d = len(original)
    pre = diagonal(original)
    pos = diagonal(devuelto)
    derecha = transpuesta(multiplicar(multiplicar(inversa(pre), inversa(izquierda)), pos))
    assert multiplicar(multiplicar(izquierda, pre), transpuesta(derecha)) == pos
    izquierda = contraction(izquierda)
    derecha = contraction(derecha)
    filtro = tensor(izquierda, derecha)
    dev_asistida = salida(filtro, matriz_pura(original))
    peso_original = traza(dev_asistida)
    assert dev_asistida == escalar(peso_original, matriz_pura(devuelto))

    uniforme_local = escalar(F(1, d), identidad(d))
    peso_local = traza(salida(filtro, tensor(uniforme_local, uniforme_local)))
    # Se elevan las tres cantidades a d para mantener el cálculo racional.
    g_entrada_d = d**d * prod(x**2 for x in original) / sum(x**2 for x in original)**d
    g_salida_d = d**d * prod(x**2 for x in devuelto) / sum(x**2 for x in devuelto)**d
    objetivo_d = peso_original**d * g_salida_d / g_entrada_d
    assert abs(determinante(izquierda) * determinante(derecha))**2 == objetivo_d
    assert 0 < objetivo_d <= peso_local**d
    if devuelto == original:
        aceptacion = peso_original / peso_local
        assert 0 < aceptacion <= 1
        assert peso_local * aceptacion == peso_original
    return objetivo_d < peso_local**d


def verificar_fidelidades():
    casos = 0
    for d in range(2, 7):
        for coeficientes in product(range(5), repeat=d):
            norma = sum(x**2 for x in coeficientes)
            if norma == 0:
                continue
            fidelidad = F(sum(coeficientes)**2, d * norma)
            g_elevado = F(d**d * prod(x**2 for x in coeficientes), norma**d)
            referencia = 1 - d * (1 - fidelidad)
            assert g_elevado >= max(0, referencia)**d
            if d == 2:
                assert referencia >= 0 and g_elevado == referencia**2
            casos += 1
        fidelidad_limite = F(d - 1, d)
        assert 1 - d * (1 - fidelidad_limite) == 0
    return casos


def main():
    verificadas = []
    for d in range(2, 5):
        inicial = [F(j, d + 1) for j in range(1, d + 1)]
        cambiada = list(reversed(inicial))
        triangular = identidad(d)
        for i in range(d - 1):
            triangular[i][i+1] = F(i + 2, d)
        for transformacion in (diagonal(list(reversed(inicial))), triangular):
            verificadas.append(verificar_rama(inicial, inicial, transformacion))
            verificadas.append(verificar_rama(inicial, cambiada, transformacion))
            verificadas.append(verificar_rama(inicial, [F(1)] * d, transformacion))

    izquierda = diagonal([F(1), F(1, 2)])
    derecha = diagonal([F(1, 2), F(1)])
    filtro = tensor(izquierda, derecha)
    asistida = traza(salida(filtro, matriz_pura([F(1), F(1)])))
    producto = traza(salida(filtro, escalar(F(1, 4), identidad(4))))
    assert (asistida, producto, asistida / producto) == (F(1, 4), F(25, 64), F(16, 25))
    print(f"Ramas con matrices no escalares {len(verificadas)}, márgenes estrictos {sum(verificadas)}")
    print(f"Ejemplo de devolución idéntica, {asistida} con reserva, {producto} sin ella, muestreo {asistida / producto}")
    print(f"Listas de coeficientes de Schmidt {verificar_fidelidades()}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Ejecuta el verificador sin -O para conservar las comprobaciones.")
    main()
