"""Reconstruye protocolos de división y reagrupación con aritmética exacta.

El entero de un Pauli usa dos bits por sitio en el orden I, X, Z, Y.
En cada tabla de dos pares se usa la convención de verificar-reagrupacion.py.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from runpy import run_path
import json

BASE = Path(__file__).resolve().parent
viejo = run_path(str(BASE / "verificar-reagrupacion.py"))
holgura = F(999999, 1000000)


def congelar(a):
    return tuple(congelar(t) for t in a) if isinstance(a, (list, tuple)) else a


@lru_cache(12)
def entrada(z, n):
    return viejo["block"](z,n)


@lru_cache(60)
def prefijo(z, n, historial):
    if not historial:
        return entrada(z,n)
    antes = prefijo(z,n,historial[:-1])
    g,bit = historial[-1]
    return viejo["project"](antes,n-len(historial)+1,g,bit)


def pbit(z,n,bit):
    return (1+(-1)**bit*F(z[0],sum(z))**n)/2


def reunir(hojas):
    """Las hojas con la misma ganancia y forma tienen un destino común."""
    cuenta = defaultdict(F)
    for c,g,w in hojas:
        cuenta[g,tuple(w)] += c
    return [(c,g,w) for (g,w),c in sorted(cuenta.items()) if c]


def hojas_directas(z,n,bit,plan):
    denominador=(2*sum(z))**n
    primero=sum(1<<(2*i) for i in range(n))
    def visitar(historial,regla):
        if regla == 0:
            return []
        st = prefijo(z,n,historial)
        coef = F(sum(st[0]),denominador)
        k = n-len(historial)
        if k==1:
            assert regla==1
            salida=viejo["terminal"](st,coef)
            return [salida] if salida is not None else []
        if k==2:
            return list(viejo["evaluate"](regla,st,coef,"").values())
        g,left,right=regla
        assert 0<g<4**k
        return visitar(historial+((g,0),),left)+visitar(historial+((g,1),),right)
    return reunir(visitar(((primero,bit),),plan))


def hojas_de_fila(fila):
    z=tuple(fila["z"])
    @lru_cache(None)
    def nodo(n,b):
        regla=fila["programas"][f"{n}:{b}"]
        if not isinstance(regla,dict):
            return hojas_directas(z,n,b,regla)
        i=regla["separar"]
        j=n-i
        assert 2<=i<=j
        ramas=[]
        for a in (0,1):
            h=b^a
            ramas.extend((c*pbit(z,j,h),g,w) for c,g,w in nodo(i,a))
            ramas.extend((c*pbit(z,i,a),g,w) for c,g,w in nodo(j,h))
        return reunir(ramas)
    n=fila["n"]
    return [(c/n,g,w) for c,g,w in reunir(nodo(n,0)+nodo(n,1))]


def ganancia(g,w,z):
    z=[F(t,sum(z)) for t in z]
    return g*holgura*min(F(1),z[0]/w[0],(z[0]+z[1])/(w[0]+w[1]))


def comprobar(datos):
    anterior=run_path(str(BASE/"verificar-amplificacion.py"))
    filas=datos["filas"]
    d=datos["profundidad"]
    bajo,alto=datos["indice_inferior"],datos["indice_superior"]
    pesos=datos["pesos"]
    assert len(filas)==len(pesos) and min(pesos)>0
    assert 0 <= datos["inicial"] < len(filas) and 0 < bajo < alto and d > 0
    menores=[];mayores=[];ampl=[];total=0; conexiones=[]
    for i,fila in enumerate(filas):
        z=fila["z"]
        assert len(z)==3 and sorted(z)==z and min(z)>0 and sum(z)==10000
        assert fila["n"]>=2
        hojas=hojas_de_fila(fila)
        assert len(hojas)==len(fila["destinos"]) and sum(c for c,g,w in hojas)<=1
        linf=lsup=F(0); destinos=set()
        for (c,g,w),j in zip(hojas,fila["destinos"]):
            assert c>0 and g>0 and min(w)>0 and sum(w)==1
            assert -1<=j<len(filas)
            if j == -1:continue
            a=ganancia(g,w,filas[j]["z"])
            assert a>1
            destinos.add(j); total+=1;ampl.append(a)
            linf+=c*pesos[j]*anterior["potencia"](a,alto,d)[0]/pesos[i]
            lsup+=c*pesos[j]*anterior["potencia"](a,bajo,d)[1]/pesos[i]
        conexiones.append(destinos)
        menores.append(linf);mayores.append(lsup)
    assert max(mayores)<1<min(menores)
    for origen in range(len(filas)):
        vistos={origen}
        pendientes=[origen]
        while pendientes:
            nuevos=conexiones[pendientes.pop()]-vistos
            pendientes.extend(nuevos)
            vistos.update(nuevos)
        assert len(vistos)==len(filas)
    inicio=tuple(filas[datos["inicial"]]["z"])
    assert min(inicio)>0
    print(len(filas),"tipos;",total,"transiciones con peso positivo")
    print("Exponente entre",F(bajo,2**d),"y",F(alto,2**d))
    print("Máxima fila inferior:",float(max(mayores)),"mínima superior:",float(min(menores)))
    print("Menor ganancia:",float(min(ampl)))
    return conexiones

if __name__=="__main__":
    comprobar(json.loads((BASE/"certificado-recuperacion.json").read_text()))
