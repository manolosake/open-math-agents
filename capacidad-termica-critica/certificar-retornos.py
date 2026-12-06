"""Verificación racional de un catálogo LOCC que permite retornos de escala."""
import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
from runpy import run_path


def leer(archivo):
    return json.loads(archivo.read_text(encoding="utf-8"))


def potencia_encerrada(potencia, base, exponente):
    profundidad = exponente.denominator.bit_length() - 1
    assert exponente.denominator == 2**profundidad
    return potencia(base, exponente.numerator, profundidad)


def verificar(archivo, directorio):
    anterior = run_path(str(directorio / "reacciones-exactas.py"))
    catalogo = anterior["leer"]("certificado-marcos.json")
    predecesor = anterior["leer"]("certificado-flujo.json")
    exponente_anterior = Fraction(predecesor["numerador"], 2**predecesor["profundidad"])
    ver = leer(archivo)
    s = Fraction(ver["numerador"], 2**ver["profundidad"])
    amortiguacion = Fraction(ver["amortiguacion"], ver["amortiguacion_den"])
    assert 2 < s < exponente_anterior < s + amortiguacion
    assert amortiguacion.denominator & (amortiguacion.denominator - 1) == 0

    filas = catalogo["filas"]
    balances = [Fraction(0) for _ in filas]
    consumos = [Fraction(0) for _ in filas]
    producciones = [Fraction(0) for _ in filas]
    estadistica = Counter()
    menores = []
    potencia = anterior["potencia"]

    def cobrar(regla, ids, amplitudes, den, frecuencia):
        n = regla["n"]
        assert n in (2, 4) and n == len(ids) == len(amplitudes) == len(regla["marcos"])
        assert all(isinstance(h,int) and 0 < h <= den for h in amplitudes) and max(amplitudes)==den
        assert isinstance(frecuencia,int) and frecuencia>0
        assert all(isinstance(j,int) and 0<=j<len(filas) for j in ids)
        for i,h in zip(ids,amplitudes):
            _,hi=potencia_encerrada(potencia,Fraction(h,den),s)
            coste=Fraction(frecuencia,n)*hi
            consumos[i]+=coste
        hojas=anterior["hojas"](regla,[filas[i]["z"] for i in ids],amplitudes)
        destinos=regla["destinos"]
        assert len(hojas)==len(destinos)
        assert sum(c for c,_,_ in hojas)<=1
        for (c,g,w),j in zip(hojas,destinos):
            assert c>0 and g>0 and sum(w)==1 and min(w)>0
            assert isinstance(j,int) and -1<=j<len(filas)
            if j<0:
                continue
            beta=anterior["arbol"]["ganancia"](g*Fraction(100,den),w,filas[j]["z"])
            assert beta>0
            z=[Fraction(z,10000) for z in filas[j]["z"]]
            lam=beta/(g*Fraction(100,den))
            assert 0<lam<1 and lam*w[0]<z[0] and lam*sum(w[:2])<sum(z[:2])
            estadistica["salidas"]+=1
            if beta<1:
                estadistica["retornos"]+=1
                menores.append(beta)
            lo,_=potencia_encerrada(potencia,beta,s+(amortiguacion if beta<1 else 0))
            producciones[j]+=frecuencia*c*lo

    assert len(ver["base"])==len(filas)
    for i,(regla,frecuencia) in enumerate(zip(filas,ver["base"])):
        n=regla["n"]
        cobrar(regla,[i]*n,[100]*n,100,frecuencia)
    assert ver["reacciones"]
    for regla in ver["reacciones"]:
        cobrar(regla,regla["entradas"],regla["amp"],regla["den"],regla["frecuencia"])
        estadistica["reacciones"]+=1
        estadistica[regla["familia"]]+=1

    for i,(produce,consume) in enumerate(zip(producciones,consumos)):
        balances[i]=produce-consume
    assert min(balances)>0,min(balances)
    assert min(consumos)>0
    menor_saldo_relativo=min(b/c for b,c in zip(balances,consumos))
    assert menor_saldo_relativo>0
    print("Exponente certificado",s,f"{float(s):.12f}")
    print("Amortiguación",amortiguacion,"exponente anterior",exponente_anterior)
    print("Tipos",len(filas),"estadísticas",dict(estadistica))
    print("Piso del saldo entero",min(balances).numerator//min(balances).denominator)
    print("Menor saldo relativo al consumo",f"{float(menor_saldo_relativo):.12g}")
    if menores:
        print("Ganancias de los retornos",float(min(menores)),"a",float(max(menores)))
    return balances


if __name__=="__main__":
    ubicacion=Path(__file__).resolve().parent
    parser=argparse.ArgumentParser()
    parser.add_argument("certificado",nargs="?",type=Path,default=ubicacion/"certificado-retornos.json")
    parser.add_argument("--base",type=Path,default=ubicacion)
    args=parser.parse_args()
    verificar(args.certificado,args.base)
