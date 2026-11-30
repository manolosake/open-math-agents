"""Comprobaciones exactas de la comparación de síndromes y del desarrollo local.

Requiere Python 3.10+ y verificar-logicas.py de la nota anterior.
La opción --hilbert contrasta los filtros con matrices complejas mediante NumPy.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
from pathlib import Path
from runpy import run_path
import sys

logicas = run_path(str(Path(__file__).with_name("verificar-logicas.py")))
sp = logicas["producto_simplectico"]


def codigos(n, rango):
    espacios = {frozenset([0])}
    for _ in range(rango):
        siguientes = set()
        for s in espacios:
            for g in range(1, 4**n):
                if g not in s and all(sp(g, h, n) == 0 for h in s):
                    siguientes.add(s | frozenset(v ^ g for v in s))
        espacios = siguientes
    return espacios


def base_de(espacio):
    base = []
    total = {0}
    for g in sorted(espacio):
        if g not in total:
            base.append(g)
            total |= {v ^ g for v in total}
    return base


def soporte(e, n):
    return (e & ((1 << n)-1)) | (e >> n)


def verificar_sindromes():
    numero, banderas = 0, 0
    for n, k in [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2)]:
        for s in codigos(n, n-k):
            base = base_de(s)
            etiquetas = [min(e ^ v for v in s) for e in range(4**n)]
            sindromes = [sum(sp(e,g,n) << j for j,g in enumerate(base)) for e in range(4**n)]
            for x in (F(0), F(1,13), F(2,5)):
                a, b = (1+x)/2, (1-x)/6
                z = (1+2*x)/(1-x)
                masas = defaultdict(lambda: defaultdict(F))
                for e, (y, l) in enumerate(zip(sindromes, etiquetas)):
                    w = soporte(e,n).bit_count()
                    masas[y][l] += a**(n-w) * b**w
                maximo = masas[0][0]/sum(masas[0].values())
                assert all(max(fila.values()) <= maximo*sum(fila.values()) for fila in masas.values())
                # Pesos de los conjuntos de sitios sin error, contando aparte
                # la dimensión del código soportada en cada subsistema.
                modelo = defaultdict(lambda: defaultdict(F))
                pesos = []
                ancho = (1 << n)-1
                for t in range(1 << n):
                    soporte_t = sum(not (soporte(v,n) & (ancho ^ t)) for v in s)
                    peso = F(soporte_t, 2**t.bit_count())
                    pesos.append(peso)
                    libres = [e for e in range(4**n) if not (soporte(e,n) & t)]
                    alfa = (1+2*x)/3
                    proba = alfa**t.bit_count() * (1-alfa)**(n-t.bit_count()) / len(libres)
                    for e in libres:
                        modelo[sindromes[e]][etiquetas[e]] += proba
                assert modelo == masas
                abajo = sum(z**t.bit_count() * p for t,p in enumerate(pesos))
                arriba = sum(z**t.bit_count() * pesos[ancho^t] for t in range(1<<n))
                assert arriba == 2**k * maximo * abajo
                # El rango de las máscaras de cambio de bit es el logaritmo
                # del número de máscaras distintas en el subespacio.
                r = len({e & ancho for e in s}).bit_length() - 1
                assert 2**k * maximo <= z**(2*(k+r))
                for t,u in combinations(range(1<<n),2):
                    assert pesos[t|u]*pesos[t&u] >= pesos[t]*pesos[u]
                banderas += len(masas)
            numero += 1
    print(numero, "códigos. Comparación en", banderas, "síndromes y márgenes con aritmética exacta.")


def krawtchouk(n, w, j):
    return sum((-1)**a * comb(w,a)*comb(n-w,j-a)
               for a in range(max(0,j-n+w),min(w,j)+1))


def verificar_desarrollo():
    for n in range(1,13):
        x = F(1,n+2)
        for w in range(n+1):
            coef = [krawtchouk(n,w,j) for j in range(n+1)]
            assert sum(t*x**j for j,t in enumerate(coef)) == (1+x)**(n-w)*(1-x)**w
        for j in range(n+1):
            for l in range(j+1):
                val = sum(comb(n,w)*krawtchouk(n,w,j)*krawtchouk(n,w,l) for w in range(n+1))
                assert val == (2**n * comb(n,j) if j==l else 0)
        # Laguerre asociados con densidad Gamma(n,1).
        def lag(j):
            return [F((-1)**a * comb(n+j-1,j-a),factorial(a)) for a in range(j+1)]
        for j in range(5):
            for l in range(j+1):
                val = sum(b*d*F(factorial(n+i+h-1),factorial(n-1))
                          for i,b in enumerate(lag(j)) for h,d in enumerate(lag(l)))
                assert val == (comb(n+j-1,j) if j==l else 0)
    print("Productos ortogonales binomiales y gamma cotejados por sus momentos exactos.")


@lru_cache(50000)
def lineal(k, tabla):
    if k == 1:
        return max(0, 2 * max(tabla) - sum(tabla))
    return max(medido(k, tabla, g) for g in range(1,4**k))


def medido(k, tabla, g):
    return sum(lineal(k-1, tuple(tabla[a]+tabla[b] for a,b in grupos))
               for grupos in logicas["grupos_hijos"](k,g))


def decodificar_truncado(n, x, d):
    # Un denominador entero común evita redondeo incluso para masas con signo.
    a, b = x.as_integer_ratio()
    entrada = []
    for e in range(4**n):
        w = soporte(e,n).bit_count()
        peso = sum(krawtchouk(n,w,j)*a**j*b**(d-j) for j in range(d+1))
        entrada.append(3**(n-w)*peso)
    tabla = tuple(entrada)
    valor = lineal(1,tabla) if n==1 else max(
        medido(n,tabla,(1 << w)-1) for w in range(1,n+1)
    )
    return F(valor, 6**n * b**d)


def verificar_optimos():
    for n,x in [(3,F(1,4)), (4,F(1,4)), (5,F(1,6))]:
        resultados = [decodificar_truncado(n,x,d) for d in range(n+1)]
        real = resultados[-1]
        for d,v in enumerate(resultados):
            error2 = sum(comb(n,j)*x**(2*j) for j in range(d+1,n+1))
            assert (real-v)**2 <= error2
        print(f"n={n}, x={x}, óptimos por grado:", ", ".join(map(str,resultados)))


def verificar_par_oculto():
    """Recorre todos los prefijos hasta simetría y descarta las hojas con déficit."""
    def con_prefijo(n, prefijo, representantes, tabla):
        k = n-len(prefijo)
        if k <= 3:
            return lineal(k, tabla)
        valores = []
        for g in logicas["generadores_distintos"](n, prefijo, representantes):
            grupos = logicas["grupos_hijos"](k, g)
            sucesores = tuple(representantes[a] for a, _ in grupos[0])
            nuevo = prefijo + (representantes[g],)
            valores.append(sum(con_prefijo(n, nuevo, sucesores,
                tuple(tabla[a]+tabla[b] for a,b in signo)) for signo in grupos))
        return max(valores)

    previstos = [F(1), F(1), F(10,9), F(32,27), F(34,27), F(320,243)]
    for n, previsto in enumerate(previstos, 1):
        # El déficit estricto de masas enteras es de al menos una unidad.
        # La derivada de todo contraste de una hoja tiene módulo <= 3*n*6**n.
        escala = 4*n*6**n
        tabla = []
        for e in range(4**n):
            w = soporte(e,n).bit_count()
            tabla.append(3**(n-w)*(escala+n-2*w))
        total = con_prefijo(n, (), tuple(range(4**n)), tuple(tabla))
        assert F(total, 6**n) == previsto
    print("Pendientes del exceso con par oculto, n=1 a 6:", ", ".join(map(str, previstos)))
    for m in range(1, 49):
        N = 2**m
        h, dh = F(1, N), F(m, N)
        s, ds = (1-h)/(N*N-1), -dh/(N*N-1)
        prob, deriv_prob = h+(2*N-1)*s, dh+(2*N-1)*ds
        bell, deriv_bell = h+(N//2-1)*s, dh+(N//2-1)*ds
        assert prob == F(3, N+1) == 2*bell
        assert 2*(deriv_bell*prob-bell*deriv_prob)/prob**2 == F(m*(N+1), 3*(N-1))
    for k in range(1,33):
        dicke = [F(2*(k-j), k*(k+1)) for j in range(k+1)]
        assert sum(dicke) == 1
        assert sum(p*F(k-j,k) for j,p in enumerate(dicke)) == F(2*k+1,3*k)
    for n in range(2,33):
        ambos = F(2,n)*F(1,2) + F(n-2,n)*F(1,4)
        assert ambos == (1+F(2,n))/4 < ((1+F(1,n))/2)**2


def verificar_hilbert():
    import numpy as np
    rng = np.random.default_rng(1985)
    def reduccion(m, t, n):
        dentro = [i for i in range(n) if t & (1<<i)]
        fuera = [i for i in range(n) if i not in dentro]
        orden = dentro + fuera + [n+i for i in dentro+fuera]
        d, e = 2**len(dentro), 2**len(fuera)
        return np.einsum("abcb->ac",m.reshape([2]*(2*n)).transpose(orden).reshape(d,e,d,e))
    cuenta = 0
    for n in (1,2,3):
        N = 2**n
        I,X,Z = np.eye(2),np.array([[0,1],[1,0]]),np.diag([1,-1])
        paulis = [np.ones((1,1))]
        for _ in range(n):
            paulis = [np.kron(p,q) for p in paulis for q in (I,X,Z,1j*X@Z)]
        for d in (2,3):
            for _ in range(5):
                filtro = rng.integers(-2,3,(d,N))+1j*rng.integers(-2,3,(d,N))
                m = filtro.conjugate().T @ filtro
                m /= np.trace(m).real
                pesos = [np.trace(reduccion(m,t,n)@reduccion(m,t,n)).real for t in range(N)]
                for t,z0 in enumerate(pesos):
                    assert pesos[(N-1)^t] <= d*z0 + 1e-11
                    for i in range(n):
                        if not (t & (1 << i)):
                            assert z0/2-1e-11 <= pesos[t|(1<<i)] <= 2*z0+1e-11
                for x in (0,.03,.27):
                    z = (1+2*x)/(1-x)
                    arriba, abajo = 0.,0.
                    for e,P in enumerate(paulis):
                        w = sum((e//(4**i))%4 != 0 for i in range(n))
                        pe = ((1+x)/2)**(n-w)*((1-x)/6)**w
                        tmat = filtro@P@filtro.conjugate().T
                        arriba += pe*abs(np.trace(tmat))**2
                        abajo += pe*np.trace(tmat@tmat.conjugate().T).real
                    candidato = sum(z**t.bit_count()*pesos[(N-1)^t] for t in range(N))
                    norma = sum(z**t.bit_count()*pesos[t] for t in range(N))
                    assert abs(arriba/abajo - candidato/norma) < 1e-10
                    cuenta += 1
    print(cuenta,"cocientes de filtros cotejados con matrices complejas directamente.")

if __name__ == "__main__":
    verificar_sindromes()
    verificar_desarrollo()
    verificar_optimos()
    verificar_par_oculto()
    if "--hilbert" in sys.argv:
        verificar_hilbert()
