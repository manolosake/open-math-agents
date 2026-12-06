"""Verifica el repertorio nuevo con aritmética racional, sin dependencias numéricas."""

import argparse
from collections import defaultdict
from fractions import Fraction as Q
import json
from math import prod
from pathlib import Path
from runpy import run_path


def integer_weights(values, size):
    assert len(values) == size
    assert all(type(value) is int and value > 0 for value in values)
    return values


def partial_prefix_leaves(engine, rule, shapes, amplitudes):
    """Verifica el programa de tres paridades con prefijo de soporte propio."""
    n = rule["n"]
    first = rule["primero"]
    supports = [(first >> (2 * i)) & 3 for i in range(n)]
    assert n == 4 and 0 < first < 4**n
    assert all(axis in (0, 1) for axis in supports) and sum(supports) in (2, 3)
    assert len(rule["marcos"]) == n and set(rule["programas"]) == {"4:0", "4:1"}
    perms = engine["permutaciones"]
    entries = [
        (10000, *(shape[z] for z in perms[frame]))
        for shape, frame in zip(shapes, rule["marcos"])
    ]
    masses, derivatives = [], []
    for e in range(4**n):
        labels = [(e >> (2 * i)) & 3 for i in range(n)]
        p = prod(row[label] for row, label in zip(entries, labels))
        score = sum(a if label == 0 else -a for a, label in zip(amplitudes, labels))
        masses.append(p)
        derivatives.append(p * score)
    assert sum(masses) == 20000**n and sum(derivatives) == 0
    total_input = n * sum(masses)
    pauli = engine["pauli"]
    output = defaultdict(Q)
    for sign in (0, 1):
        state = pauli["project"]((masses, derivatives), n, first, sign)
        second, left, right = rule["programas"][f"4:{sign}"]
        assert type(second) is int and 0 < second < 64
        for sign2, third in enumerate((left, right)):
            assert type(third) is int and 0 <= third < 16
            if third == 0:
                continue
            middle = pauli["project"](state, n - 1, second, sign2)
            for sign3 in (0, 1):
                final = pauli["project"](middle, n - 2, third, sign3)
                leaf = pauli["terminal"](final, Q(sum(final[0]), total_input))
                if leaf is not None:
                    p, g, profile = leaf
                    output[g / 100, tuple(profile)] += p
    return [(p, g, w) for (g, w), p in sorted(output.items())]

def verify(file_path, base_path, as_json=False):
    engine = run_path(str(base_path / "reacciones-exactas.py"))
    frames = engine["leer"]("certificado-marcos.json")
    rules_base = frames["filas"]
    num_types = len(rules_base)
    new = json.loads(file_path.read_text(encoding="utf-8"))
    exponent = Q(*new["exponente"])
    assert 2 < exponent < Q(61138877, 16777216)
    depth = exponent.denominator.bit_length() - 1
    assert exponent.denominator == 2**depth
    assert len(new["relojes"]["unidades"]) == num_types
    scales = [Q(*raw) for raw in new["relojes"]["unidades"]]
    forward = Q(*new["relojes"]["factor"])
    assert min(scales) > 0 and forward >= Q(101, 100)
    frequencies = integer_weights(new["frecuencias_base"], num_types)
    # Cada tipo se puede preparar desde un par crudo con dilución uniforme.
    assert all(sum(row["z"]) == 10000 and min(row["z"]) > 0 for row in rules_base)
    base_rules = [
        dict(row, entradas=[i] * row["n"], amp=[100] * row["n"], den=100,
             frecuencia=frequency)
        for i, (row, frequency) in enumerate(zip(rules_base, frequencies))
    ]
    balance = [Q(0)] * num_types
    total_transitions = output_count = returns = 0
    min_forward = None
    for rid, rule in enumerate(base_rules + new["reglas"]):
        n = rule["n"]
        assert n in (2, 4)
        frequency = rule["frecuencia"]
        assert type(frequency) is int and frequency > 0
        ids = rule["entradas"]
        assert len(ids) == n and all(type(i) is int and 0 <= i < num_types for i in ids)
        aa = integer_weights(rule["amp"], n)
        den = rule["den"]
        assert type(den) is int and den == max(aa)
        alphas = [Q(a, den) for a in aa]
        for i, a in zip(ids, alphas):
            _, upper = engine["potencia"](a, exponent.numerator, depth)
            balance[i] -= Q(frequency, n) * upper
        shapes = [rules_base[i]["z"] for i in ids]
        if "primero" in rule:
            leaves = partial_prefix_leaves(engine, rule, shapes, aa)
        else:
            leaves = engine["hojas"](rule, shapes, aa)
        assert len(leaves) == len(rule["destinos"]) and sum(row[0] for row in leaves) <= 1
        for (c, g, shape), j in zip(leaves, rule["destinos"]):
            assert c > 0 and g > 0 and min(shape) > 0 and sum(shape) == 1
            assert type(j) is int and -1 <= j < num_types
            if j == -1:
                continue
            beta = engine["arbol"]["ganancia"](g * Q(100, den), shape, rules_base[j]["z"])
            for i, a in zip(ids, alphas):
                ratio = beta * scales[i] / (a * scales[j])
                assert ratio >= forward, (rid, i, j, ratio)
                min_forward = ratio if min_forward is None else min(min_forward, ratio)
                total_transitions += 1
            low, _ = engine["potencia"](beta, exponent.numerator, depth)
            balance[j] += frequency * c * low
            output_count += 1
            returns += beta < max(alphas)
    assert min(balance) > 0
    assert min_forward is not None
    nu = (exponent - 2) / (exponent - 1)
    partial = sum("primero" in rule for rule in new["reglas"])
    if as_json:
        print(json.dumps({
            "tipos":num_types, "reglas":num_types+len(new["reglas"]), "parciales":partial,
            "salidas":output_count, "relaciones":total_transitions, "retornos":returns,
            "avance":str(min_forward), "saldo":int(min(balance)),
            "s":[exponent.numerator,exponent.denominator], "s_decimal":f"{float(exponent):.12f}",
            "nu":[nu.numerator,nu.denominator], "nu_decimal":f"{float(nu):.12f}",
        }))
        return
    print(f"{num_types} tipos, {num_types + len(new['reglas'])} reglas activas")
    print(f"{partial} reglas comienzan por una paridad de dos o tres sitios en un bloque de cuatro")
    print(f"{output_count} salidas, {total_transitions} relaciones de escala, {returns} retornos físicos")
    print(f"Avance mínimo {min_forward} = {float(min_forward):.12f}")
    print(f"Menor saldo racional > {int(min(balance))}")
    print(f"Exponente LOCC {exponent} = {float(exponent):.12f}")
    print(f"Exponente del logaritmo de la espera crítica {nu} = {float(nu):.12f}")


def main():
    if not __debug__:
        raise SystemExit("Ejecuta el verificador sin -O.")
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificado", type=Path, nargs="?", default=here / "certificado-amplitudes.json")
    parser.add_argument("--base", type=Path, default=here)
    parser.add_argument("--json", action="store_true", help="emitir los conteos certificados en JSON")
    args = parser.parse_args()
    verify(args.certificado, args.base, args.json)


if __name__ == "__main__":
    main()
