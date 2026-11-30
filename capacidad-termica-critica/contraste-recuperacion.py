"""Contrastes independientes de los teoremas de forma y de recuperación.

Python >= 3.10. La opción --hilbert usa NumPy para contrastar filtros complejos.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import prod
import sys


def repeticion(entradas):
    # Cada Pauli lleva un bit de desplazamiento y un bit de fase.
    masas = [F(0)] * 4
    for palabra in product(range(4), repeat=len(entradas)):
        bits = {e >> 1 for e in palabra}
        if len(bits) == 1:
            etiqueta = 2 * bits.pop() + sum(e & 1 for e in palabra) % 2
            masas[etiqueta] += prod(entrada[e] for e, entrada in zip(palabra, entradas))
    orden = sorted(masas, reverse=True)
    exceso = 2 * orden[0] - sum(orden)
    r_dos = prod((a-b)/(c+d) for a, b, c, d in entradas)
    r_uno = prod(1 + (2*a-1)/(2*d) for a, b, c, d in entradas)
    assert 1 + exceso / sum(orden[2:]) == r_dos
    assert 1 + exceso / (2*orden[-1]) <= r_uno
    if all(c == d for a, b, c, d in entradas):
        assert 1 + exceso / (2*orden[-1]) == r_uno
    assert exceso == prod(a-b for a, b, c, d in entradas) - prod(c+d for a, b, c, d in entradas)


def emparejamiento(a, b):
    return (((a & (b >> 1)) ^ (b & (a >> 1))) & 0x55555555).bit_count() % 2


def base(elementos):
    espacio = {0}
    generadores = []
    for v in sorted(elementos):
        if v not in espacio:
            generadores.append(v)
            espacio |= {u ^ v for u in espacio}
    return tuple(generadores)


def isotropos(n):
    familia = [{frozenset({0})}]
    for grado in range(n-1):
        siguiente = set()
        for espacio in familia[-1]:
            g = base(espacio)
            for v in range(1, 4**n):
                if v not in espacio and all(not emparejamiento(v,u) for u in g):
                    siguiente.add(espacio | {v ^ u for u in espacio})
        familia.append(siguiente)
    return familia


def sindrome(e, g):
    return sum(emparejamiento(e, u) << i for i, u in enumerate(g))


def criterio(n, espacio, y):
    g = base(espacio)
    for t in range(1, 2**n):
        mascara = sum(3 << (2*j) for j in range(n) if t & (1 << j))
        activos = {v & mascara for v in espacio}
        if len(activos) >= 2**t.bit_count():
            continue
        if any(emparejamiento(a,b) for a,b in combinations(base(activos), 2)):
            continue
        ok = True
        for coef in range(2**len(g)):
            v = 0
            for i,u in enumerate(g):
                if coef & (1 << i):
                    v ^= u
            if not (v & ~mascara) and (coef & y).bit_count() % 2:
                ok = False
                break
        if ok:
            return True
    return False


def chequear_codigos(n):
    familia = isotropos(n)
    prefijos = [s for grado in familia for s in grado]
    realizable = {s: set() for s in prefijos}
    # Una medición terminal de n-1 filas deja cuatro clases de Bell por síndrome.
    for terminal in familia[-1]:
        generadores = base(terminal)
        por_sindrome = defaultdict(dict)
        for e in range(4**n):
            clase = min(e ^ v for v in terminal)
            tabla = por_sindrome[sindrome(e,generadores)]
            masa, der = tabla.get(clase,(0,0))
            ceros = sum(((e >> (2*j)) & 3) == 0 for j in range(n))
            peso = 3**ceros
            tabla[clase] = (masa+peso, der+peso*(2*ceros-n))
        for tabla in por_sindrome.values():
            assert len(tabla) == 4
            total = sum(p for p,d in tabla.values())
            pendiente = sum(d for p,d in tabla.values())
            for representante,(p,d) in tabla.items():
                if 2*p == total and 2*d > pendiente:
                    for s in prefijos:
                        if s <= terminal:
                            realizable[s].add(sindrome(representante, base(s)))
    total = 0
    for s, posibles in realizable.items():
        for y in range(len(s)):
            assert criterio(n,s,y) == (y in posibles), (n,s,y)
            total += 1
    return total


def chequear_celdas(x, mmax=9):
    alfa = (1+2*x)/3
    r = (1-alfa**2)/4
    ley = [1-3*r, r, r, r]
    caminata = {(0,0): F(1)}
    for m in range(1,mmax+1):
        siguiente = defaultdict(F)
        for (pos,k),p in caminata.items():
            for bit,v in enumerate(ley):
                nueva = pos ^ bit
                siguiente[nueva, m if nueva == 0 else k] += p*v
        caminata = siguiente
        for k in range(m+1):
            j = m-k
            esperado = (1+3*alfa**(2*k))/4 * (3*r*(1-r)**(j-1) if j else 1)
            observado = sum(p for (pos,ultima),p in caminata.items() if ultima==k)
            assert esperado == observado


def matrices():
    import numpy as np
    rng = np.random.default_rng(47613)
    paulis = np.asarray([np.eye(2),np.diag([1,-1]),[[0,1],[1,0]],[[0,-1j],[1j,0]]])
    pruebas = positivas = 0
    for n in range(1,5):
        dim = 2**n
        palabras = list(product(range(4), repeat=n))
        ps = []
        for palabra in palabras:
            p = np.asarray([[1.]])
            for k in palabra:
                p = np.kron(p,paulis[k])
            ps.append(p)
        ps = np.asarray(ps)
        for intento in range(36):
            entradas = []
            for _ in range(n):
                a = rng.uniform(.505,.85)
                otros = sorted(rng.dirichlet([2.,2.,2.])*(1-a), reverse=True)
                entradas.append([a,*otros])
            pesos = [prod(entrada[k] for entrada,k in zip(entradas,palabra)) for palabra in palabras]
            def ruido():
                return rng.normal(size=(2,dim))+1j*rng.normal(size=(2,dim))
            C = ruido()
            D = C.conj() if intento % 3 == 0 else ruido()
            if intento % 3 == 2:
                C *= .025
                D *= .025
                C[0,0] += 1
                D[0,0] += 1
                C[1,-1] += 1
                D[1,-1] += 1
            salidas = C @ ps.transpose(0,2,1) @ D.T
            amplitudes = np.einsum('kij,eij->ek',paulis.conj(),salidas)
            masas = np.sort(np.asarray(pesos) @ (abs(amplitudes)**2)/(2*dim))
            W = 2*masas[-1] - masas.sum()
            K = prod((a-b)/(c+d) for a,b,c,d in entradas)
            K1 = prod(1+(2*a-1)/(2*d) for a,b,c,d in entradas)
            assert W <= (K-1)*masas[:2].sum()+1e-10*masas.sum()
            assert W <= (K1-1)*2*masas[0]+1e-10*masas.sum()
            pruebas += 1
            positivas += W>0
    print(f"{pruebas} filtros complejos, {positivas} con exceso positivo")


if __name__ == "__main__":
    muestras = [tuple(F(v,sum(fila)) for v in fila)
                for fila in [(7,3,2,1),(10,3,3,3),(18,7,4,4),(19,5,4,1)]]
    total = 0
    for n in range(1,5):
        for entradas in product(muestras, repeat=n):
            repeticion(entradas)
            total += 1
    casos = [chequear_codigos(n) for n in (1,2,3)]
    for x in (F(0), F(1,13), F(1,4)):
        chequear_celdas(x)
    print(total,"productos de entradas; prefijos con síndrome por tamaño:",casos)
    print("27 leyes completas de la última visita a cero")
    if "--hilbert" in sys.argv:
        matrices()
