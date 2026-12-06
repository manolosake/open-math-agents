"""Verifica con aritmética racional el orden y los dos balances del catálogo."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
from runpy import run_path


def exponente(datos):
    numerador = datos["numerador"]
    denominador = datos["denominador"]
    profundidad = denominador.bit_length() - 1
    assert denominador == 2**profundidad and numerador > 2 * denominador
    return Fraction(numerador, denominador), numerador, profundidad


def comprobar(archivo, directorio):
    fisica = run_path(str(directorio / "reacciones-exactas.py"))
    catalogo = fisica["leer"]("certificado-retornos.json")
    tipos = fisica["leer"]("certificado-marcos.json")["filas"]
    certificado = json.loads(archivo.read_text(encoding="utf-8"))
    produccion = certificado["produccion"]
    consumo = certificado["consumo"]
    s, num_s, profundidad_s = exponente(produccion)
    r, num_r, profundidad_r = exponente(consumo)
    anterior = Fraction(catalogo["numerador"], 2**catalogo["profundidad"])
    assert 2 < r < s < anterior

    cantidad = len(tipos)
    unidades = [Fraction(*par) for par in certificado["relojes"]["unidades"]]
    factor = Fraction(*certificado["relojes"]["factor"])
    precios = consumo["precios"]
    assert len(unidades) == cantidad and min(unidades) > 0 and factor > 1
    assert len(precios) == cantidad and all(type(v) is int and v > 0 for v in precios)
    assert len(produccion["base"]) == cantidad
    assert len(produccion["adicionales"]) == len(catalogo["reacciones"])
    assert all(type(f) is int and f > 0 for f in produccion["base"])
    assert all(type(f) is int and f >= 0 for f in produccion["adicionales"])

    reglas = [
        (regla, [tipo] * regla["n"], [100] * regla["n"], 100, frecuencia)
        for tipo, (regla, frecuencia) in enumerate(zip(tipos, produccion["base"]))
    ]
    reglas.extend(
        (regla, regla["entradas"], regla["amp"], regla["den"], frecuencia)
        for regla, frecuencia in zip(catalogo["reacciones"], produccion["adicionales"])
    )
    balance = [Fraction(0) for _ in tipos]
    margen_minimo = Fraction(1)
    avance_minimo = None
    relaciones = retornos = salidas = 0

    for numero, (regla, entradas, amplitudes, escala, frecuencia) in enumerate(reglas, 1):
        n = regla["n"]
        assert n in (2, 4) and n == len(entradas) == len(amplitudes)
        assert all(type(i) is int and 0 <= i < cantidad for i in entradas)
        assert all(type(a) is int and a > 0 for a in amplitudes)
        assert escala == max(amplitudes)
        alfas = [Fraction(a, escala) for a in amplitudes]
        consumo_inferior = Fraction(0)
        produccion_superior = Fraction(0)

        for i, alfa in zip(entradas, alfas):
            _, alto_s = fisica["potencia"](alfa, num_s, profundidad_s)
            bajo_r, _ = fisica["potencia"](alfa, num_r, profundidad_r)
            balance[i] -= Fraction(frecuencia, n) * alto_s
            consumo_inferior += Fraction(precios[i], n) * bajo_r

        hojas = fisica["hojas"](regla, [tipos[i]["z"] for i in entradas], amplitudes)
        assert len(hojas) == len(regla["destinos"])
        assert sum(c for c, _, _ in hojas) <= 1
        for (c, ganancia, perfil), j in zip(hojas, regla["destinos"]):
            assert type(j) is int and -1 <= j < cantidad
            if j == -1:
                continue
            beta = fisica["arbol"]["ganancia"](
                ganancia * Fraction(100, escala), perfil, tipos[j]["z"]
            )
            assert c > 0 and beta > 0
            salidas += 1
            retornos += beta < max(alfas)
            for i, alfa in zip(entradas, alfas):
                avance = beta * unidades[i] / (alfa * unidades[j])
                assert avance >= factor, (numero, i, j, avance)
                avance_minimo = avance if avance_minimo is None else min(avance_minimo, avance)
                relaciones += 1

            bajo_s, _ = fisica["potencia"](beta, num_s, profundidad_s)
            _, alto_r = fisica["potencia"](beta, num_r, profundidad_r)
            balance[j] += frecuencia * c * bajo_s
            produccion_superior += precios[j] * c * alto_r

        assert consumo_inferior > produccion_superior, numero
        margen_minimo = min(margen_minimo, 1 - produccion_superior / consumo_inferior)

    assert min(balance) > 0, min(balance)
    assert avance_minimo is not None
    print(f"Tipos {cantidad}, reglas {len(reglas)}, salidas {salidas}")
    print(f"Relaciones {relaciones}, retornos físicos {retornos}, avance mínimo {avance_minimo}")
    print(f"Intervalo del catálogo [{r}, {s}] = [{float(r):.12f}, {float(s):.12f}]")
    print(f"Parte entera del saldo mínimo {int(min(balance))}, margen dual ≈ {float(margen_minimo):.8g}")
    for etiqueta, potencia in [("cota inferior", s), ("cota superior", r)]:
        exponente_critico = (potencia - 2) / (s - 1)
        print(f"Exponente en el mismo corte, {etiqueta} {exponente_critico} ≈ {float(exponente_critico):.12f}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Ejecuta el verificador sin -O para conservar las comprobaciones.")
    base = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificado", nargs="?", type=Path, default=base / "certificado-arranque.json")
    parser.add_argument("--base", type=Path, default=base, help="carpeta del catálogo original")
    argumentos = parser.parse_args()
    comprobar(argumentos.certificado, argumentos.base)
