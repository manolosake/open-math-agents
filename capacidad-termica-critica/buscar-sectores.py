"""Certificados de proyección e isotropización en registros de S_n. Python 3."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import permutations
from math import factorial
from pathlib import Path

spec = spec_from_file_location("momentos", Path(__file__).with_name("verificar-permutaciones.py"))
m = module_from_spec(spec)
spec.loader.exec_module(m)


@lru_cache(None)
def particiones(n, tope):
    if n == 0:
        return ((),)
    return tuple((k,) + resto for k in range(min(n, tope), 0, -1)
                 for resto in particiones(n-k, k))


@lru_cache(None)
def celdas(forma):
    return frozenset((i,j) for i, longitud in enumerate(forma) for j in range(longitud))


@lru_cache(None)
def caracter(forma, ciclos):
    if not ciclos:
        return int(not forma)
    n, largo = sum(forma), ciclos[0]
    total = 0
    for menor in particiones(n-largo, n):
        if not celdas(menor) <= celdas(forma):
            continue
        banda = celdas(forma) - celdas(menor)
        if any({(i+1,j),(i,j+1),(i+1,j+1)} <= banda for i,j in banda):
            continue
        vistas = set()
        pendientes = [next(iter(banda))]
        while pendientes:
            i,j = pendientes.pop()
            if (i,j) in vistas:
                continue
            vistas.add((i,j))
            pendientes.extend((r,s) for r,s in ((i+1,j),(i-1,j),(i,j+1),(i,j-1))
                              if (r,s) in banda and (r,s) not in vistas)
        if len(vistas) == largo:
            filas = len({i for i,j in banda})
            total += (-1)**(filas-1) * caracter(menor,ciclos[1:])
    return total


@lru_cache(None)
def tipo(p):
    pendientes = set(range(len(p)))
    longitudes = []
    while pendientes:
        i = next(iter(pendientes))
        k = 0
        while i in pendientes:
            pendientes.remove(i)
            k += 1
            i = p[i]
        longitudes.append(k)
    return tuple(sorted(longitudes, reverse=True))


def tabla(n):
    grupo = tuple(permutations(range(n)))
    clases = defaultdict(list)
    for p in grupo:
        clases[tipo(p)].append(p)
    formas = [v for v in clases if caracter(v,(1,)*n)>1]
    datos = {v:defaultdict(lambda: [0,0]) for v in formas}
    suma = 0
    for a,clase in clases.items():
        p = clase[0]
        ip = m.inv(p)
        central = [(h,m.inv(h)) for h in grupo if m.componer(h,p)==m.componer(p,h)]
        restantes = set(grupo)
        while restantes:
            q = min(restantes)
            orbita = {m.componer(h,m.componer(q,ih)) for h,ih in central}
            restantes.difference_update(orbita)
            peso = len(clase)*len(orbita)
            suma += peso
            b, c = tipo(q), tipo(m.componer(ip,q))
            pol = tuple(m.denominador_polinomio(p,q,F(1)))
            for v in formas:
                datos[v][pol][0] += peso*caracter(v,a)*caracter(v,b)
                datos[v][pol][1] += peso*caracter(v,c)
    assert suma == factorial(n)**2
    assert sum(caracter(v,(1,)*n)**2 for v in clases) == factorial(n)
    return datos


def registro(datos,n,v,u):
    f = caracter(v,(1,)*n)
    masa = F(0)
    solapamiento = F(0)
    for pol,(a,b) in datos[v].items():
        den = m.evaluar(pol,u)
        assert den > 0
        masa += F(a)/den
        solapamiento += F(b)/den
    base = factorial(n)**2
    return f*f*masa/base, f*solapamiento/base


if __name__ == "__main__":
    import sys
    for n in map(int,sys.argv[1:] or [3,4,5]):
        datos = tabla(n)
        print("n =",n,flush=True)
        for v in sorted(datos):
            f = caracter(v,(1,)*n)
            def exceso(u):
                p,w = registro(datos,n,v,u)
                return f*w-p
            assert exceso(F(0)) <= 0 and exceso(F(1)) > 0
            abajo, arriba = F(0), F(1)
            for _ in range(24):
                medio = (abajo + arriba)/2
                if exceso(medio)>0:
                    arriba = medio
                else:
                    abajo = medio
            p,w = registro(datos,n,v,arriba)
            fila = (v, f, float(abajo), float(arriba), float(p))
            print("forma %s, dimensión %d, intervalo [%.9f, %.9f], masa %.8g" % fila,flush=True)
            assert exceso(abajo)<=0<exceso(arriba)
