"""Flujos de pares de Bell con formas y excesos distintos (Python 3.10+)."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from math import prod
from pathlib import Path
from runpy import run_path
import json

BASE = Path(__file__).resolve().parent
arbol = run_path(str(BASE / "verificar-recuperacion.py"))
pauli = arbol["viejo"]
potencia = run_path(str(BASE / "verificar-amplificacion.py"))["potencia"]
permutaciones = tuple(permutations(range(3)))

def leer(nombre):
    return json.loads((BASE/nombre).read_text(encoding="utf-8"))

def hojas(fila,formas,amplitudes):
    """c por entrada inicial. Las amplitudes son centésimas de la escala común."""
    n = fila["n"]
    assert n in (2,4) and len(formas) == len(amplitudes) == len(fila["marcos"]) == n
    sitios = []
    for z, h, marco in zip(formas,amplitudes,fila["marcos"]):
        assert len(z)==3 and sum(z)==10000 and min(z)>0 and list(z)==sorted(z)
        assert isinstance(h,int) and h>0 and 0<=marco<6
        sitios.append(((10000,)+tuple(z[i] for i in permutaciones[marco]),h))

    @lru_cache(None)
    def directos(sub,bit):
        k = len(sub)
        p, d = [], []
        for etiqueta in range(4**k):
            errores = [(etiqueta>>(2*i)) & 3 for i in range(k)]
            peso = prod(val[e] for (val,_),e in zip(sub,errores))
            score = sum(h if e==0 else -h for (_,h),e in zip(sub,errores))
            p.append(peso)
            d.append(peso*score)
        normalizador = 20000**k
        assert sum(p)==normalizador and sum(d)==0
        estado = pauli["project"]((p,d),k,sum(4**i for i in range(k)),bit)
        def visitar(st,m,plan):
            if plan==0:
                return []
            coef = F(sum(st[0]),normalizador)
            if m==1:
                assert plan==1
                hoja = pauli["terminal"](st,coef)
                return [hoja] if hoja else []
            if m==2:
                return list(pauli["evaluate"](plan,st,coef,"").values())
            control,izq,der = plan
            assert 0<control<4**m
            return [hoja for b,r in enumerate((izq,der)) for hoja in
                    visitar(pauli["project"](st,m,control,b),m-1,r)]
        return visitar(estado,k-1,fila["programas"][f"{k}:{bit}"])

    def pbit(sub,bit):
        return (1+(-1)**bit*prod(F(val[1],10000) for val,_ in sub))/2

    @lru_cache(None)
    def visitar(sub,b):
        plan = fila["programas"][f"{len(sub)}:{b}"]
        if not isinstance(plan,dict):
            return directos(sub,b)
        k = plan["separar"]
        assert 2<=k<=len(sub)-k
        izq,der = sub[:k],sub[k:]
        ramas = []
        for a in (0,1):
            otro = a^b
            ramas.extend((c*pbit(der,otro),g,w) for c,g,w in visitar(izq,a))
            ramas.extend((c*pbit(izq,a),g,w) for c,g,w in visitar(der,otro))
        return ramas
    ent = tuple(sitios)
    return [(c/n,g/100,w) for c,g,w in arbol["reunir"](visitar(ent,0)+visitar(ent,1))]

def fisica(base,accion,mixta):
    filas = base["filas"]
    n = accion["n"]
    ids = accion["entradas"] if mixta else [accion["origen"]]*n
    amp = accion["cent"] if mixta else [100]*n
    assert len(ids)==len(amp)==n and all(0<=i<len(filas) for i in ids)
    hs = hojas(accion,[filas[j]["z"] for j in ids],amp)
    assert sum(c for c,_,_ in hs)<=1
    assert len(hs)==len(accion["destinos"])
    resultado = []
    for (c,g,w),j in zip(hs,accion["destinos"]):
        assert c>0 and g>0 and min(w)>0 and sum(w)==1 and -1<=j<len(filas)
        if j==-1:
            continue
        beta = arbol["ganancia"](g,w,filas[j]["z"])
        assert beta > F(max(amp),100)
        resultado.append((j,c,beta))
    return [(j,F(1,n),F(a,100)) for j,a in zip(ids,amp)],resultado

def verificar_marcos(base):
    filas,v = base["filas"],base["pesos"]
    d,lo,hi = (base[k] for k in ("profundidad","indice_inferior","indice_superior"))
    assert len(filas)==len(v) and min(v)>0 and 0<lo<hi and d>0
    edges = []
    superiores,inferiores,gan = [],[],[]
    assert len(filas)==412 and sum(len(set(r["marcos"]))>1 for r in filas)==245
    for i,fila in enumerate(filas):
        _,sal = fisica(base,dict(fila,origen=i),False)
        superiores.append(sum(c*v[j]*potencia(a,lo,d)[1]/v[i] for j,c,a in sal))
        inferiores.append(sum(c*v[j]*potencia(a,hi,d)[0]/v[i] for j,c,a in sal))
        edges.append([j for j,_,_ in sal])
        gan.extend(a for _,_,a in sal)
        if all(m==0 for m in fila["marcos"]):
            assert hojas(fila,[fila["z"]]*fila["n"],[100]*fila["n"])==arbol["hojas_de_fila"](fila)
    assert len(gan)==2474 and max(superiores)<1<min(inferiores)
    for inicio in range(len(filas)):
        vistos={inicio}
        pendientes=[inicio]
        while pendientes:
            for j in edges[pendientes.pop()]:
                if j not in vistos:
                    vistos.add(j)
                    pendientes.append(j)
        assert len(vistos)==len(filas)
    print(len(filas),"tipos,",len(gan),"salidas. Intervalo",F(lo,2**d),F(hi,2**d))
    print("Extremos de Collatz:",float(max(superiores)),float(min(inferiores)),
          "ganancia mínima:",float(min(gan)))

def verificar_flujo(base,cert,archivado=True):
    ids = list(range(len(base["filas"])))
    cuenta = [F(0)]*len(ids)
    k,d = cert["numerador"],cert["profundidad"]
    assert 2*2**d<k<base["indice_inferior"]*F(2**d,2**base["profundidad"])
    assert len(cert["base"])==len(ids) and all(isinstance(a,int) and a>0 for a in cert["base"])
    assert cert["reacciones"] and all(isinstance(a["frecuencia"],int) and a["frecuencia"]>0 for a in cert["reacciones"])
    for j in ids:
        _,sal = fisica(base,dict(base["filas"][j],origen=j),False)
        f = cert["base"][j]
        cuenta[j]-=f
        for i,c,beta in sal:
            cuenta[i]+=f*c*potencia(beta,k,d)[0]
    for a in cert["reacciones"]:
        demanda,sal = fisica(base,a,True)
        assert len(set(zip(a["entradas"],a["cent"])))>1
        for i,c,h in demanda:
            cuenta[i]-=a["frecuencia"]*c*potencia(h,k,d)[1]
        for i,c,beta in sal:
            cuenta[i]+=a["frecuencia"]*c*potencia(beta,k,d)[0]
    assert min(cuenta)>0
    if archivado:
        assert F(k,2**d)==F(15300551,4194304) and len(ids)==412 and len(cert["reacciones"])==85
        assert min(cuenta)>622 and sum(cert["base"])+sum(a["frecuencia"] for a in cert["reacciones"])==80795067061377008
    print("Exponente",F(k,2**d),float(F(k,2**d)),len(cert["reacciones"]),"reacciones adicionales")
    print("Menor excedente racional >",int(min(cuenta)),
          "a escala",sum(cert["base"])+sum(a["frecuencia"] for a in cert["reacciones"]))
    return cuenta

if __name__=="__main__":
    base=leer("certificado-marcos.json")
    verificar_marcos(base)
    verificar_flujo(base,leer("certificado-flujo.json"))
