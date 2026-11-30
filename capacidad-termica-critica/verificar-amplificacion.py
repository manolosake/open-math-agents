"""Intervalo racional para el exponente y comprobaciones aritméticas de la nota.

Sólo requiere Python 3.10+ y los archivos de reagrupación incluidos con las fuentes.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, isqrt
from pathlib import Path
from runpy import run_path
import json

BASE = Path(__file__).resolve().parent
ESCALA = 10**23

def techo(n, d):
    return (n+d-1)//d

def raiz_sup(n):
    r = isqrt(n)
    return r if r*r == n else r+1

@lru_cache(None)
def potencia(a, k, profundidad):
    """Encierra a**(k/2**profundidad) con raíces y productos de enteros."""
    entero, fraccion = divmod(k, 1 << profundidad)
    inicio = a**entero
    bajo = inicio.numerator*ESCALA//inicio.denominator
    alto = techo(inicio.numerator*ESCALA, inicio.denominator)
    rl = a.numerator*ESCALA//a.denominator
    ru = techo(a.numerator*ESCALA, a.denominator)
    for b in range(profundidad-1, -1, -1):
        rl = isqrt(rl*ESCALA)
        ru = raiz_sup(ru*ESCALA)
        if (fraccion >> b) & 1:
            bajo = bajo*rl//ESCALA
            alto = techo(alto*ru, ESCALA)
    return F(bajo, ESCALA), F(alto, ESCALA)

def leer_ramas():
    anteriores = run_path(str(BASE/"verificar-reagrupacion.py"))
    datos = json.loads((BASE/"certificado-reagrupacion.json").read_text())
    pesos = json.loads((BASE/"pesos-espectrales.json").read_text())["pesos"]
    assert len(pesos) == len(datos["rows"]) == 66 and min(pesos) > 0
    filas = []
    for origen in datos["rows"]:
        salidas = anteriores["output_branches"](origen["z"],origen["rule"],datos["plans"])
        assert set(salidas) == set(origen["targets"])
        aristas = []
        for clave, (c,g,w) in salidas.items():
            destino=origen["targets"][clave]
            z=[F(v,10000) for v in datos["rows"][destino]["z"]]
            lam=F(999999,1000000)*min(F(1), z[0]/w[0], sum(z[:2])/sum(w[:2]))
            aristas.append((destino,c,lam*g))
        filas.append(aristas)
    return filas, pesos

def espectro():
    filas, pesos = leer_ramas()
    for inicio in range(len(filas)):
        vistos={inicio}
        cola=[inicio]
        while cola:
            for j,c,g in filas[cola.pop()]:
                assert c > 0 and F(126,100) < g < 19
                if j not in vistos:
                    vistos.add(j)
                    cola.append(j)
        assert len(vistos) == len(filas)
    assert sum(map(len,filas)) == 1533
    d = 28
    k0 = int(F(367953656,10**8)*(1 << d))
    k1 = techo(F(367953657,10**8).numerator*(1 << d),F(367953657,10**8).denominator)
    l0, h1 = [], []
    for i, fila in enumerate(filas):
        l0.append(sum(c*pesos[j]*potencia(g,k0,d)[1]/pesos[i] for j,c,g in fila))
        h1.append(sum(c*pesos[j]*potencia(g,k1,d)[0]/pesos[i] for j,c,g in fila))
    assert max(l0) < 1 < min(h1)
    bajo,alto = F(k0,1<<d), F(k1,1<<d)
    nu_bajo,nu_alto=(bajo-2)/(bajo-1),(alto-2)/(alto-1)
    assert F(367953655,10**8) < bajo < alto < F(367953658,10**8)
    assert F(62680113,10**8) < nu_bajo < nu_alto < F(62680115,10**8)
    print("66 tipos, 1 533 hojas, grafo fuertemente conexo")
    print(f"{k0}/2^28 < s < {k1}/2^28")
    print(f"Mayor fila en el extremo inferior {float(max(l0)):.12f}")
    print(f"Menor fila en el extremo superior {float(min(h1)):.12f}")
    print(f"Exponente crítico entre {float(nu_bajo):.10f} y {float(nu_alto):.10f}")

def pruebas_independientes():
    for a in (F(1,3),F(1),F(11,7),F(18),F(227,19)):
        for d in (1,3,7):
            for k in (1, (1<<d)+3, 3*(1<<d)+1):
                l,h = potencia(a,k,d)
                assert l**(1<<d) <= a**k <= h**(1<<d)
    # La malla inversa redondea a un tipo realizable; sus restos son sumables.
    A = 256
    y = F(1,7)
    for i in range(10,500):
        z=y*F(7,i)
        for g in (F(5,4),F(3,2),F(19)):
            w = g*z
            v=A*y/techo((A*y/w).numerator,(A*y/w).denominator)
            assert w/(1+w/(A*y)) <= v <= w and v >= F(6,5)*z
    # Éxito y exceso del cierre isotrópico para entradas de distinta fidelidad.
    for t in range(1,10):
        D = 1 << t
        for j in range(1,8):
            f=F(1)
            for i in range(t):
                f *= (1+F((i+j)%9+1,20))/2
            ruido=(1-f)/(D*D-1)
            p=f+(2*D-1)*ruido
            wp=f+(F(D,2)-1)*ruido
            assert 2*wp-p == (D*f-1)/(D-1)
    print("Potencias diádicas, redondeo físico y filtro final verificados")

if __name__ == "__main__":
    espectro()
    pruebas_independientes()

