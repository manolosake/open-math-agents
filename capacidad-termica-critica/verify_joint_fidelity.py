"""Check the local-operations rate certificate for pooling unequal Bell fidelities.

Use Python 3.10 or later. With --characters each physical rule is recomputed in
two representations. Every accepted numerical inequality uses only integers and
fractions. The final decimal is for display.
"""
import argparse
import json
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

from verify_collective_syndrome_rate import physical_rule, power_interval


def physical_records(catalogue, entry, crosscheck):
    if entry["kind"] == "catalogue":
        index = entry["index"]
        assert type(index) is int and 0 <= index < len(catalogue["rules"])
        rule = catalogue["rules"][index]
        program = catalogue["programs"][rule["program"]]
    elif entry["kind"] == "four":
        rule = entry["rule"]
        program = entry["program"]
    else:
        raise ValueError("The certificate requires a four-input measurement program.")

    records = physical_rule(catalogue["types"], program, rule)
    if crosscheck:
        from verify_syndrome_characters import character_outputs

        independent = dict(catalogue, programs=[program])
        assert records == character_outputs(independent, dict(rule, program=0))
    return records


def verify(certificate_path, *, crosscheck=False):
    certificate = json.loads(certificate_path.read_bytes())
    source = certificate_path.with_name(certificate["catalogue"]).read_bytes()
    assert sha256(source).hexdigest() == certificate["catalogue_sha256"]
    catalogue = json.loads(source)

    s = Fraction(*certificate["exponent"])
    assert 2 < s < Fraction(7397, 2048)
    assert certificate["schedule"] == "advancing"
    denominator = certificate["assignment_denominator"]
    assert type(denominator) is int and denominator > 0
    types = certificate["types"]
    shapes = catalogue["types"]
    units = [Fraction(*pair) for pair in catalogue["scale_units"]]
    assert len(units) == len(shapes) and min(units) > 0
    assert all(len(w) == 3 and sorted(w) == w and min(w) > 0 and sum(w) == 10000
               for w in shapes)
    assert len(types) == len(set(types)) and types
    assert all(type(i) is int and 0 <= i < len(shapes) for i in types)
    balances = {i: [Fraction(0) for _ in range(4)] for i in types}
    used = set()
    least_advance = None
    classes = allocations = above_native = 0

    for flow in certificate["flow"]:
        index = str(flow["rule"])
        frequency = flow["frequency"]
        assert index not in used and type(frequency) is int and frequency > 0
        used.add(index)
        inputs, leaves = physical_records(catalogue, certificate["rules"][index], crosscheck)
        for i, quantity, amplitude in inputs:
            assert i in balances and min(quantity, amplitude) > 0
            balances[i][0] -= frequency * quantity * power_interval(amplitude, s)[1]

        assigned = Counter()
        for leaf, target, numerator, weight in flow["assignments"]:
            assert all(type(v) is int for v in (leaf, target, numerator, weight))
            assert 0 <= leaf < len(leaves) and target in balances and min(numerator, weight) > 0
            probability, gain, profile = leaves[leaf]
            assert probability > 0 and gain > 0 and min(profile) >= 0
            assert list(profile) == sorted(profile) and sum(profile) == 1
            assigned[leaf] += weight
            k = Fraction(numerator, denominator)
            nominal_gain = k * gain
            advance = min(nominal_gain * units[i] / (amplitude * units[target])
                          for i, _, amplitude in inputs)
            assert advance > 1
            if least_advance is None or advance < least_advance:
                least_advance = advance
            lo, hi = power_interval(nominal_gain, s)
            z1, z2 = (Fraction(v, 10000) for v in shapes[target][:2])
            margins = (1, 1 - k, z1 - k * profile[0],
                       z1 + z2 - k * (profile[0] + profile[1]))
            for position, margin in enumerate(margins):
                # A negative margin reverses the endpoint needed for a lower bound.
                endpoint = lo if margin >= 0 else hi
                balances[target][position] += weight * probability * margin * endpoint / k
            allocations += 1
            above_native += numerator > denominator

        assert assigned and max(assigned.values()) <= frequency
        classes += len(assigned)

    assert used == set(certificate["rules"])
    minima = [min(row[h] for row in balances.values()) for h in range(4)]
    assert all(m > 0 for m in minima)
    return {
        "exponent": str(s), "decimal": float(s), "types": len(types), "rules": len(used),
        "output_classes": classes, "assignments": allocations,
        "nominal_above_native": above_native, "strict_balances": 4 * len(types),
        "least_advance": str(least_advance),
        "floors_of_minimum_balances": [m.numerator // m.denominator for m in minima],
    }


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", nargs="?", type=Path,
                        default=Path(__file__).with_name("joint-fidelity-certificate.json"))
    parser.add_argument("--characters", action="store_true")
    args = parser.parse_args()
    print(json.dumps(verify(args.certificate.resolve(), crosscheck=args.characters), indent=2))
