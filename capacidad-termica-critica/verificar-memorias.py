"""Certificados exactos de las dimensiones, del filtro isotrópico y del exponente óptico.

Python 3.10 o posterior, biblioteca estándar. Los tres verificadores de las
notas anteriores deben estar junto a este archivo.
"""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
import json

BASE = Path(__file__).resolve().parent
potencia = run_path(str(BASE / "verificar-amplificacion.py"))["potencia"]
g0num = 3527
prof = 14


def s(d):
    return F(d-1, d+1)


def razon_h_superior(d, m):
    """Extremo superior de h(d)/h(m) en el exponente racional inferior."""
    a = F(d-1, m-1)
    return a * F(m+1, d+1) * potencia(a, g0num, prof)[1]


def dimensiones():
    assert 9**g0num * 81**(2**prof) < 130**(2**prof)
    assert 130**4 < 9*81**4
    cotas = []
    for d in range(2, 32):
        for e in range(d, 128):
            if (d,e) != (8,8):
                cotas.append(razon_h_superior(d, d*e) + razon_h_superior(e, d*e))
        inv = potencia(F(1,d), g0num, prof)[1]
        cotas.append(inv * (1 + razon_h_superior(d,128)))
    cotas.append(2 * potencia(F(1,32), g0num, prof)[1])
    assert max(cotas) < F(9999,10000)
    print("Dimensiones distintas del par (8,8):", len(cotas), "cotas racionales; máxima", float(max(cotas)))


def comprimir(d, k, y):
    b = F(d-k, k*d-1)
    return (y+b)/(1+b*y), (d*y-1+k*(d-y))/(d*d-1)


def filtros_y_memoria():
    cuenta = 0
    for d in range(2,19):
        for k in range(2,d+1):
            for j in range(11):
                y = 1+F(j*(d-1),10)
                z,p = comprimir(d,k,y)
                assert p*(z+1)/(k+1) == (y+1)/(d+1)
                assert p*(z-1)/(k-1) == (y-1)/(d-1)
                assert s(d)*(z-1)/(z+1) == s(k)*(y-1)/(y+1)
                f = y/d
                b = (1-f)/(d*d-1)
                alf = f-b
                assert p == alf+b*d*k and p*z == k*alf+b*d
                cuenta += 1
    for d in range(1,100):
        delta = s(2*d)-s(d)
        assert 1-s(2*d)*s(d) == 3*delta and delta > s(2*d+2)-s(d+1)
    for d in (2,3,5,8,17):
        for x in (F(1,100),F(1,10),F(1,2)):
            xi = x/(2+x)
            y = F(1)
            for _ in range(14):
                r = (y-1)/(y+1)/s(d)
                z,p = comprimir(2*d,d,(1+x)*y)
                out = (z-1)/(z+1)/s(d)
                assert out == (s(d)*r+xi)/(s(2*d)*(1+xi*s(d)*r))
                assert z > y and 0 < p < 1
                y=z
    print("Compresiones exactas:", cuenta, "y recurrencias de memoria verificadas")


def exponente_optico():
    datos = json.loads((BASE/"certificado-memorias.json").read_text())
    ver = run_path(str(BASE/"verificar-recuperacion.py"))
    ver["comprobar"](datos)
    den = 2**datos["profundidad"]
    lo, hi = (F(datos[k],den) for k in ("indice_inferior","indice_superior"))
    assert hi < F(365583,100000)
    assert F(36558,10000) < lo < hi
    print("Intervalo decimal exterior:", float(lo), float(hi))


if __name__ == "__main__":
    dimensiones()
    filtros_y_memoria()
    exponente_optico()
