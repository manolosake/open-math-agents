"""Identidades de dilución y filtrado con aritmética racional exacta."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod


def subconjuntos(sitios):
    return [frozenset(s) for k in range(len(sitios) + 1)
            for s in combinations(sitios, k)]


def pesos(d, xs):
    y = prod(1 + x for x in xs) - 1
    assert 0 < y <= d - 1
    h = (2 + y) / (d + 1)
    a, b = 1 - h, 1 + y - h
    ws = {}
    for t in subconjuntos(range(len(xs)))[1:]:
        xt = prod(xs[i] for i in t)
        pt = prod(1 + xs[i] for i in t)
        ws[t] = xt * (b - a * (1 + y) * (-1)**len(t) / pt) / (b*b - a*a)
    return ws, h, y


def comprobar(d, xs, dims):
    ws, h, y = pesos(d, xs)
    assert all(dj >= d for dj in dims)
    assert sum(ws.values()) == 1 and min(ws.values()) >= 0
    conjuntos = subconjuntos(range(len(xs)))
    momentos = {}
    for s in conjuntos:
        mest = sum(w * (1+y if t <= s else h if t & s else 1)
                   for t, w in ws.items())
        assert mest == prod(1 + xs[i] for i in s)
        momentos[s] = mest / prod(dims[i] for i in s)
    for exitos in conjuntos:
        prob = sum((-1)**len(t-exitos) * momentos[t]
                   for t in conjuntos if exitos <= t)
        esperado = prod((1+x)/dim if i in exitos else 1-(1+x)/dim
                        for i, (x, dim) in enumerate(zip(xs, dims)))
        assert prob == esperado
    return len(conjuntos)


def composiciones_ordenadas(n):
    return [(a,b,c,n-a-b-c) for a in range(n+1) for b in range(a+1)
            for c in range(b+1) if 0 <= n-a-b-c <= c]


def comprobar_memoria():
    # Cociente por el generador medido. Se cuentan las 16 etiquetas originales.
    cuenta = 0
    for memoria in composiciones_ordenadas(13):
        xmem = max(Q(0), 2*Q(memoria[0],13)-1)
        for sonda in composiciones_ordenadas(12):
            ex = max(0, 2*sonda[0]-12)
            usonda = Q(ex, ex+2*sonda[-1]) if ex else Q(0)
            maximo = max(xmem, usonda)
            for ga in (1,2,3):
                for gb in (1,2,3):
                    hojas = [[],[]]
                    for i in range(4):
                        for j in range(4):
                            igual = (i^ga, j^gb)
                            if (i,j) > igual:
                                continue
                            signo = int(i not in (0,ga)) ^ int(j not in (0,gb))
                            hojas[signo].append(memoria[i]*sonda[j]
                                                + memoria[igual[0]]*sonda[igual[1]])
                    saldo = Q(0)
                    for hoja in hojas:
                        assert len(hoja) == 4
                        p = sum(hoja)
                        if p:
                            assert 2*max(hoja)-p <= p*maximo
                            saldo += max(0, 2*max(hoja)-Q(3,2)*p)
                            cuenta += 1
                    v = Q(ex,12)
                    potencial = max(0,xmem-Q(1,2))
                    peso = v+2*Q(sonda[gb],12)
                    cota = (1-peso)*potencial+max(0,v-peso/2) if ex else potencial
                    assert saldo/(13*12) <= cota
    return cuenta


def main():
    pruebas = [(2, [Q(1, 10)] * 4, [2, 3, 2, 5]),
               (2, [Q(0), Q(1, 8), Q(1, 4), Q(1, 7)], [2]*4),
               (2, [Q(1, 3), Q(1, 2)], [7, 3]),
               (4, [Q(1, 3), Q(1), Q(1, 2)], [4, 7, 5])]
    for n in range(1, 9):
        for d in (2, 3, 5):
            xs = [Q((i + d) % 5, 12*n) for i in range(n)]
            if any(xs):
                pruebas.append((d, xs, [d + i % 3 for i in range(n)]))
    cuenta = sum(comprobar(d, xs, ds) for d, xs, ds in pruebas)
    for u in [Q(i, 7) for i in range(12)]:
        for v in [Q(j, 9) for j in range(16)]:
            r, s, t = Q(5, 12), Q(1, 12), Q(1, 3)
            raiz = Q(1, 4)
            assert raiz**2 == r**2 - t**2
            criterio = 2*r*s*(u*u + v*v) - 2*t*t*u*v + 4*u*v*s*raiz
            assert criterio == 2*r*s*(u-v)**2 >= 0
    for dim in range(2, 10):
        for q in [Q(1), Q(3, 2), Q(13), Q(51)]:
            f = (q + Q(1, dim)) / (q + dim)
            assert (dim*f-Q(1, dim))/(1-f) == q
    assert (Q(13)+Q(1, 2))/(13+2) == Q(9, 10)
    print(len(pruebas), "productos y", cuenta, "patrones de Bell comprobados")
    print("192 filtros en el umbral de dos extensiones y 32 inversiones exactas")
    print(comprobar_memoria(), "ramas de un par de memoria y una sonda anisótropa verificadas")


if __name__ == "__main__":
    main()
