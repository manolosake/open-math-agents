"""Optimización exacta de las paridades lógicas del manuscrito (Python 3.10+).

Por defecto se calculan los óptimos hasta cinco pares. --seis amplía la tabla.
Las probabilidades y sus derivadas se almacenan como enteros con un mismo
denominador por bloque. La división se realiza al evaluar el objetivo.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import isqrt
import sys


def producto_simplectico(a, b, qubits):
    mascara = (1 << qubits) - 1
    cruces = ((a & mascara) & (b >> qubits)) ^ ((b & mascara) & (a >> qubits))
    return cruces.bit_count() % 2


@lru_cache(None)
def grupos_hijos(qubits, generador):
    """Da para cada signo los dos errores físicos de cada etiqueta hija."""
    palabras = range(1, 4**qubits)
    pareja = next(p for p in palabras if producto_simplectico(p, generador, qubits))
    ortogonales = [
        p for p in palabras
        if not producto_simplectico(p, generador, qubits)
        and not producto_simplectico(p, pareja, qubits)
    ]
    base_x, base_z = [], []
    while ortogonales:
        a = ortogonales[0]
        b = next(p for p in ortogonales if producto_simplectico(a, p, qubits))
        base_x.append(a)
        base_z.append(b)
        ortogonales = [
            p for p in ortogonales
            if not producto_simplectico(a, p, qubits) and not producto_simplectico(b, p, qubits)
        ]
    elementos = [0]
    for p in base_x + base_z:
        elementos.extend([v ^ p for v in elementos])
    return tuple(
        tuple((v ^ representante, v ^ representante ^ generador) for v in elementos)
        for representante in (0, pareja)
    )


@lru_cache(30000)
def optimo(qubits, ley, tangente):
    if qubits > 1:
        return max(medir(qubits, ley, g, tangente) for g in range(1, 4**qubits))
    masa = sum(p for p, _ in ley)
    if masa == 0:
        return Fraction(0)
    # La comparación lexicográfica rompe los empates de masa por la derivada derecha.
    maxima, derivada = max(ley)
    if not tangente:
        return Fraction(max(0, 2 * maxima - masa)**2, masa)
    assert 2 * maxima <= masa
    if 2 * maxima < masa:
        return Fraction(0)
    exceso = max(0, 2 * derivada - sum(d for _, d in ley))
    return Fraction(exceso**2, masa)


def medir(qubits, ley, generador, tangente):
    valor = Fraction(0)
    for grupos in grupos_hijos(qubits, generador):
        hija = tuple(
            (ley[a][0] + ley[b][0], ley[a][1] + ley[b][1])
            for a, b in grupos
        )
        valor += optimo(qubits - 1, hija, tangente)
    return valor


@lru_cache(None)
def generadores_distintos(n, prefijo, representantes):
    """Un representante por simetría de sitios y de Clifford local que fija el prefijo."""
    filas = len(prefijo)
    columnas = [(0, 0)] * n
    for fila, palabra in enumerate(prefijo):
        columnas = [
            (a | (((palabra >> i) & 1) << fila),
             b | (((palabra >> (n+i)) & 1) << fila))
            for i, (a, b) in enumerate(columnas)
        ]
    bit = 1 << filas
    distintos = {}
    for g in range(1, len(representantes)):
        palabra = representantes[g]
        firma = []
        for i, (a, b) in enumerate(columnas):
            aa = a | (((palabra >> i) & 1) * bit)
            bb = b | (((palabra >> (n+i)) & 1) * bit)
            # GL(2,2) actúa permutando las tres combinaciones de columnas.
            firma.append(tuple(sorted((aa, bb, aa ^ bb))))
        distintos.setdefault(tuple(sorted(firma)), g)
    return tuple(distintos.values())


def valor_por_simetrias(n, prefijo, representantes, ley, tangente):
    qubits = n - len(prefijo)
    if qubits <= 3:
        return optimo(qubits, ley, tangente)
    valores = []
    for g in generadores_distintos(n, prefijo, representantes):
        grupos = grupos_hijos(qubits, g)
        prefijo_hijo = prefijo + (representantes[g],)
        representantes_hijos = tuple(representantes[a] for a, _ in grupos[0])
        valor = Fraction(0)
        for parte in grupos:
            hija = tuple(
                (ley[a][0] + ley[b][0], ley[a][1] + ley[b][1])
                for a, b in parte
            )
            valor += valor_por_simetrias(n, prefijo_hijo, representantes_hijos, hija, tangente)
        valores.append(valor)
    return max(valores)

def calculo(n, x=None, simetrias=False):
    """Devuelve los óptimos por peso inicial o su máximo si se aplican más simetrías."""
    tangente = x is None
    margen = Fraction(0) if tangente else Fraction(x)
    if n < 1 or not 0 <= margen < 1:
        raise ValueError("Se requieren n >= 1 y margen en [0, 1).")
    a, b = margen.numerator, margen.denominator
    denominador = (6*b)**n
    ley = []
    for e in range(4**n):
        peso = ((e % (1 << n)) | (e >> n)).bit_count()
        p = (3*(b+a))**(n-peso) * (b-a)**peso
        ley.append((p, p * (n-2*peso) if tangente else 0))
    ley = tuple(ley)
    if simetrias:
        resultado = valor_por_simetrias(n, (), tuple(range(4**n)), ley, tangente)
        return [resultado / denominador]
    if n == 1:
        return [optimo(1, ley, tangente) / denominador]
    # Por las permutaciones y las rotaciones de Clifford de un qubit, el peso
    # es el único invariante de la primera comprobación sobre esta fuente.
    return [
        medir(n, ley, (1 << peso) - 1, tangente) / denominador
        for peso in range(1, n+1)
    ]


def prefijo_de_cuatro():
    """Enumeración independiente. Agrupa las 256 palabras originales sin cambiar de base."""
    n = 4
    primeros = (15, 48)
    subespacio = (0, 15, 48, 63)
    opciones = {}
    for g in range(1, 256):
        if any(producto_simplectico(g, h, n) for h in primeros):
            continue
        if min(g ^ v for v in subespacio) != g:
            continue
        aumentado = subespacio + tuple(v ^ g for v in subespacio)
        clases = defaultdict(lambda: defaultdict(lambda: [0, 0]))
        for e in range(256):
            y = producto_simplectico(e, 15, n) + 2 * producto_simplectico(e, 48, n)
            z = producto_simplectico(e, g, n)
            etiqueta = min(e ^ v for v in aumentado)
            peso = ((e & 15) | (e >> 4)).bit_count()
            masa = 3**(4-peso)
            clases[y, z][etiqueta][0] += masa
            clases[y, z][etiqueta][1] += masa * (4-2*peso)
        por_sindrome = []
        for y in range(4):
            valor = Fraction(0)
            for z in range(2):
                masas = clases[y, z].values()
                maxima, derivada = max(tuple(par) for par in masas)
                masa = sum(p for p, _ in masas)
                assert 2 * maxima <= masa
                if 2 * maxima == masa:
                    exceso = max(0, 2 * derivada - sum(d for _, d in masas))
                    valor += Fraction(exceso**2, masa * 6**4)
            por_sindrome.append(valor)
        opciones[g] = por_sindrome
    optimos = [max(valores[y] for valores in opciones.values()) for y in range(4)]
    assert len(opciones) == 15
    assert [opciones[g][y] for y, g in enumerate((192, 4, 3, 3))] == optimos
    assert optimos == [Fraction(64,117), Fraction(2,9), Fraction(8,45), Fraction(8,45)]
    fijos = Counter(map(sum, opciones.values()))
    assert fijos == {Fraction(7,18): 4, Fraction(49,117): 4, Fraction(64,117): 4,
                     Fraction(2,3): 2, Fraction(4,5): 1}
    assert sum(optimos) / max(fijos) == Fraction(329,234)
    print("Prefijo de cuatro pares. Adaptativo:", sum(optimos), "Fijo:", max(fijos))


if __name__ == "__main__":
    prefijo_de_cuatro()
    conocidos = [Fraction(1), Fraction(1), Fraction(56,45), Fraction(196,135), Fraction(137,81), Fraction(907,486)]
    for n in range(1, 7 if "--seis" in sys.argv else 6):
        valores = calculo(n, simetrias=n >= 6)
        if n in (4, 5):
            assert max(calculo(n, simetrias=True)) == max(valores)
        if n <= len(conocidos):
            assert max(valores) == conocidos[n-1]
        x = Fraction(1, 2*(isqrt(n-1)+1))
        j = max(calculo(n, x, simetrias=n >= 6))
        if n == 6:
            assert j == Fraction(21986680478390117, 377895886469642592)
        assert 0 < j <= 1
        print(f"n={n}, máximo tangente={max(valores)}, x={x}, "
              f"J exacto={j}, J={float(j):.8f}", flush=True)

