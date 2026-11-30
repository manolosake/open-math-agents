"""Cálculos independientes para las secciones 6.1--6.4. Sólo biblioteca estándar."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from math import prod


def rango(filas):
    pivotes = {}
    for v in filas:
        while v and v.bit_length() in pivotes:
            v ^= pivotes[v.bit_length()]
        if v:
            pivotes[v.bit_length()] = v
    return len(pivotes)


def columnas(m):
    aristas = list(combinations(range(m), 2))
    multiplicidades = Counter()
    for u,v in product(range(2**m), repeat=2):
        s = sum(((((u>>i)&(v>>j)) ^ ((v>>i)&(u>>j))) & 1) << k
                for k,(i,j) in enumerate(aristas))
        multiplicidades[s] += 1
    return aristas, multiplicidades


def verificar_fourier(m):
    aristas, frecuencias = columnas(m)
    modulo = 2**len(aristas)
    rangos = []
    for a in range(modulo):
        filas = [0]*m
        for k,(i,j) in enumerate(aristas):
            if (a >> k) & 1:
                filas[i] |= 1 << j
                filas[j] |= 1 << i
        r = rango(filas)
        transformada = sum((-1)**((a & s).bit_count() % 2)*n
                            for s,n in frecuencias.items())
        assert transformada == 2**(2*m-r)
        rangos.append(r)
    actual = Counter({0:1})
    for j in range(1,8):
        siguiente = Counter()
        for a,n in actual.items():
            for b,k in frecuencias.items():
                siguiente[a^b] += n*k
        actual = siguiente
        p = F(actual[0],2**(2*m*j))
        espectro = sum(F(1,2**(j*r)) for r in rangos)/modulo
        lagrangianos = prod(2**t+1 for t in range(1,j+1))
        assert p == espectro and p <= F(lagrangianos,2**(m*j))
    return modulo


def muestrear(n,m,semilla):
    # Pauli en enteros con n bits de X seguidos de n bits de Z.
    mascara = 2**n - 1
    azar = Random(semilla)
    def simp(u,v):
        return ((((u >> n) & v) ^ ((v >> n) & u)) & mascara).bit_count() % 2
    parejas = []
    def muestra_ortogonal():
        v = azar.getrandbits(2*n)
        for s,t in parejas:
            p,q = simp(v,t),simp(v,s)
            if p:
                v ^= s
            if q:
                v ^= t
        return v
    for _ in range(m):
        v = muestra_ortogonal()
        while not v:
            v = muestra_ortogonal()
        w = muestra_ortogonal()
        while not simp(v,w):
            w = muestra_ortogonal()
        parejas.append((v,w))
    generadores = [v for v,w in parejas]
    assert rango(generadores) == m
    H = [(((a>>n)&b)^((b>>n)&a)) & mascara for a,b in combinations(generadores,2)]
    assert all(h.bit_count()%2==0 for h in H)
    r = rango(H)
    assert r <= min(n-1,len(H))
    return r


def recuperar(entradas, traslaciones, t):
    """Distribución exacta de los sitios conservados tras estimar el desplazamiento."""
    n = len(entradas)
    def prefijo(s):
        return tuple(e>>1 for e in s[:t])
    def distancia(a,b):
        return sum(i!=j for i,j in zip(a,b))
    crudo = Counter()
    correcto = Counter()
    corregido = Counter()
    bien = F(0)
    for errores in product(range(4), repeat=n):
        p = prod(a[k] for a,k in zip(entradas,errores))
        crudo[errores[t:]] += p
        for s in traslaciones:
            w = p / len(traslaciones)
            obs = tuple(e^a for e,a in zip(errores,s))
            est = min(traslaciones, key=lambda v:distancia(prefijo(v),prefijo(obs)))
            rem = tuple(o^v for o,v in zip(obs[t:],est[t:]))
            corregido[rem] += w
            if est == s:
                bien += w
                correcto[rem] += w
    assert all(correcto[k]==bien*p for k,p in crudo.items())
    assert sum(abs(p-corregido[k]) for k,p in crudo.items())/2 <= 1-bien
    return bien


if __name__ == "__main__":
    print("Caracteres de Fourier contrastados:",sum(verificar_fourier(m) for m in (2,3,4,5)))
    for n,m in [(64,6),(64,17),(256,15),(256,28),(512,25),(512,42)]:
        valores = [muestrear(n,m,440+i) for i in range(6)]
        print(f"n={n}, m={m}, rango de H en seis muestras:",valores)
    # X en tres sitios y Z en los dos primeros; las palabras conmutan.
    # Los dígitos locales son I,Z,X,Y, y se descarta la fase de los Paulis.
    prefijo = [(0,0,0),(2,2,2),(1,1,0),(3,3,2)]
    for x in (F(0),F(1,9),F(1,3)):
        par = [(1+x)/2]+[(1-x)/6]*3
        for t in (1,2):
            assert 0 < recuperar([par]*3, prefijo, t) < 1
    print("Seis correcciones por distancia en bloques de tres pares con fracciones exactas")
