#!/usr/bin/env python3
"""Certificado racional de la tasa de exponente 19/5. Sólo requiere Python 3."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

# ejes I,X,Z,Y. Cada fila da 10000 z, v, código y los destinos
# (j, 100000 lambda). Para Q van primero las hojas L y luego H.
ROWS = [
    ((2490, 2820, 4690), 100000, "Q", (1, 99968), (2, 99981)),
    ((2116, 2993, 4891), 112467, "B", (3, 99987), None),
    ((2802, 3147, 4051), 90363, "Q", (4, 99994), (5, 99997)),
    ((2364, 2440, 5196), 105140, "B", (6, 99979), None),
    ((2256, 3534, 4210), 103665, "B", (7, 99998), None),
    ((2401, 3121, 4478), 98283, "B", (9, 99998), None),
    ((2832, 2875, 4293), 90592, "Q", (4, 99998), (10, 99986)),
    ((2177, 3314, 4509), 106733, "B", (11, 99986), None),
    ((2643, 2817, 4540), 93954, "Q", (1, 99998), (8, 99919)),
    ((2251, 3138, 4611), 103719, "B", (3, 99998), None),
    ((2853, 2990, 4157), 88950, "Q", (4, 99998), (5, 99514)),
]
# prefijo del síndrome -> (tercera medida, X lógico, Z lógico)
FINAL = {
    "00": ("IIZZ", "IIXX", "ZIIZ"),
    "01": ("IIXX", "IIIX", "IIZZ"),
    "10": ("IIIX", "IIXI", "IZZI"),
    "11": ("IIXI", "IIIX", "ZIIZ"),
}
PAULIS = "IXZY"


def check(condition, message):
    if not condition:
        raise ValueError(message)


def comm(a, b):
    """Producto simpléctico de dos palabras de Pauli."""
    return sum(x != "I" and y != "I" and x != y for x, y in zip(a, b)) % 2


def number(p):
    return sum(PAULIS.index(c) << (2 * i) for i, c in enumerate(p))


def validate_code(measures, logical_x, logical_z):
    n = len(logical_x)
    check(len(measures) == n - 1, "número de medidas")
    check(all(len(p) == n for p in [*measures, logical_z]), "longitud")
    for a, b in combinations(measures, 2):
        check(comm(a, b) == 0, "dos medidas incompatibles")
    span = {0}
    for p in measures:
        check(number(p) not in span, "medidas dependientes")
        span |= {u ^ number(p) for u in span}
        check(comm(p, logical_x) == comm(p, logical_z) == 0, "lógicos incompatibles")
    check(comm(logical_x, logical_z) == 1, "los lógicos deben anticonmutar")


def leaf(word):
    if len(word) == 2:
        syndrome = str(comm(word, "XX"))
        logical_x, logical_z = "IX", "ZZ"
    else:
        a = comm(word, "XXXX")
        b = comm(word, "IXXI" if a else "ZZII")
        measure, logical_x, logical_z = FINAL[f"{a}{b}"]
        syndrome = f"{a}{b}{comm(word, measure)}"
    logical = comm(word, logical_z) + 2 * comm(word, logical_x)
    return syndrome, logical


def class_of(syndrome):
    if syndrome == "000":
        return "H"
    if syndrome in {"0", "010", "100", "101", "110", "111"}:
        return "L"
    return None


def spectrum(z):
    check(sum(z) == 10000 and tuple(sorted(z)) == z and min(z) > 0, "espectro")
    return tuple(F(k, 10000) for k in z)


def distributions(z, n):
    """Masa y derivada de masa en x=0, para todos los síndromes."""
    weights = dict(zip(PAULIS, (F(1, 2), *(t / 2 for t in z))))
    out = {}
    for word in product(PAULIS, repeat=n):
        tag, label = leaf(word)
        mass, derivative = out.setdefault(tag, ([F(0)] * 4, [F(0)] * 4))
        atom = prod(weights[c] for c in word)
        mass[label] += atom
        derivative[label] += atom * (2 * word.count("I") - n)
    check(len(out) == 2 ** (n - 1), "síndromes omitidos")
    check(sum(sum(q) for q, _ in out.values()) == 1, "masa total")
    check(sum(sum(d) for _, d in out.values()) == 0, "derivada total")
    return out


def power_lower(a):
    """Piso de 10^9 a^(19/5), dividido por 10^9. Sólo enteros."""
    scale = 10 ** 9
    right = scale ** 5 * a.numerator ** 19
    factor = a.denominator ** 19
    low, high = 0, scale
    while high ** 5 * factor <= right:
        high *= 2
    while high - low > 1:
        mid = (low + high) // 2
        if mid ** 5 * factor <= right:
            low = mid
        else:
            high = mid
    check(low ** 5 * factor <= right < (low + 1) ** 5 * factor, "raíz quinta")
    return F(low, scale)


def floor_units(a, scale):
    return a.numerator * scale // a.denominator


def main():
    validate_code(["XX"], "IX", "ZZ")
    for prefix, (measure, lx, lz) in FINAL.items():
        second = "ZZII" if prefix[0] == "0" else "IXXI"
        validate_code(["XXXX", second, measure], lx, lz)

    ratios, upper_ratios, gains, slacks = [], [], [], []
    accepted_count = 0
    for i, (shape, weight, code, low_target, high_target) in enumerate(ROWS, 1):
        n = 2 if code == "B" else 4
        z = spectrum(shape)
        ratio = upper_ratio = F(0)
        for tag, (q, dq) in sorted(distributions(z, n).items()):
            branch = class_of(tag)
            if branch is None:
                continue
            target, scaled_lambda = high_target if branch == "H" else low_target
            target_z = spectrum(ROWS[target - 1][0])
            target_weight = ROWS[target - 1][1]
            lam = F(scaled_lambda, 100000)
            check(0 < lam < 1, "fracción de dilución")
            p = sum(q)
            best = q.index(max(q))
            check(p > 0 and 2 * q[best] == p and q.count(q[best]) == 1, f"cara {i}/{tag}")
            w = sorted(2 * value / p for key, value in enumerate(q) if key != best)
            g = (2 * dq[best] - sum(dq)) / p
            gain = lam * g
            slacks.extend(sum(target_z[:k]) - lam * sum(w[:k]) for k in (1, 2))
            gains.append(gain)
            coefficient = p * target_weight / (n * weight)
            power = power_lower(gain)
            ratio += coefficient * power
            upper_ratio += coefficient * (power + F(1, 10**9))
            accepted_count += 1
        ratios.append(ratio)
        upper_ratios.append(upper_ratio)
        print(f"tipo {i:2d}    R_i > {floor_units(ratio, 10**6)}/1000000")
    check(min(slacks) > 0, "reajuste por permutaciones")
    check(min(gains) > F(13, 10), "crecimiento de todas las ramas")
    check(min(ratios) > F(1002, 1000), "certificado de orden 19/5")
    check(max(upper_ratios) < F(401, 400), "extremo superior de las filas")
    check(F(401, 400) ** 100 < F(13, 10), "balance de orden 379/100")
    print(f"{accepted_count} ramas verificadas; R_i > 1.002 para todo i.")
    print("Piso de 10^6 por la ganancia mínima:", floor_units(min(gains), 10**6))
    print("Piso de 10^9 por la holgura mínima:", floor_units(min(slacks), 10**9))
    print("Techo de 10^6 por la fila superior:", -floor_units(-max(upper_ratios), 10**6))


if __name__ == "__main__":
    main()

