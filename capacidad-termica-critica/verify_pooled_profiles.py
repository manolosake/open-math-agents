"""Verify pooled Bell-error profiles and the resulting optical rate with rational bounds.

The physical input types and instruments are supplied by the companion certificate.
Each allocation counts a fraction of a rule's occurrences and applies a specified
mixing probability to a measured output class. No numerical optimizer is needed.
"""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

from verify_collective_syndrome_rate import physical_rule, power_interval


def verify(root, cert, *, characters=False):
    payload = (root / cert["instruments"]).read_bytes()
    assert sha256(payload).hexdigest() == cert["instruments_sha256"]
    original = json.loads(payload)
    rules = dict(enumerate(original["rules"]))
    for key, rule in cert.get("extra_instruments", {}).items():
        index = int(key)
        assert index >= len(original["rules"]) and index not in rules
        rules[index] = rule

    shapes = original["types"]
    scales = [Fraction(*v) for v in original["scale_units"]]
    assert len(scales) == len(shapes) and min(scales) > 0
    assert all(len(z) == 3 and sorted(z) == z and min(z) > 0 and sum(z) == 10000
               for z in shapes)
    targets = [(Fraction(z[0], 10000), Fraction(z[0] + z[1], 10000)) for z in shapes]
    exponent = Fraction(*cert["exponent"])
    assert 2 < exponent < Fraction(181, 50)
    denominator = cert["retention_denominator"]
    assert type(denominator) is int and denominator > 0

    # At each type the first budget counts pairs. The others count the two
    # cumulative coordinates needed to convert the averaged error profile.
    balances = [[Fraction(0) for _ in range(3)] for _ in shapes]
    least_advance = None
    classes = inputs = allocations = needs_pooling = 0
    seen = set()
    for row in cert["flows"]:
        index = row["rule"]
        frequency = row["frequency"]
        assert type(index) is int and index in rules and index not in seen
        assert type(frequency) is int and frequency > 0
        seen.add(index)
        rule = rules[index]
        program = rule["program"]
        assert type(program) is int and 0 <= program < len(original["programs"])
        if characters:
            from verify_syndrome_characters import character_outputs
            consumed, leaves = character_outputs(original, rule)
            direct = physical_rule(shapes, original["programs"][program], rule)
            assert (consumed, leaves) == direct
        else:
            consumed, leaves = physical_rule(shapes, original["programs"][program], rule)

        for target, probability, amplitude in consumed:
            balances[target][0] -= frequency * probability * power_interval(amplitude, exponent)[1]
        assigned = defaultdict(int)
        for label, target, numerator, quantity in row["allocations"]:
            assert all(type(k) is int for k in (label, target, numerator, quantity))
            assert 0 <= label < len(leaves) and 0 <= target < len(shapes)
            assert 0 < numerator < denominator and quantity > 0
            assigned[label] += quantity
            probability, gain, shape = leaves[label]
            retention = Fraction(numerator, denominator)
            retained_gain = retention * gain
            advance = min(retained_gain * scales[i] / (amplitude * scales[target])
                          for i, _, amplitude in consumed)
            assert advance > 1
            if least_advance is None or advance < least_advance:
                least_advance = advance
            lower, upper = power_interval(retained_gain, exponent)
            count = quantity * probability
            balances[target][0] += count * lower
            margins = (targets[target][0] - retention * shape[0],
                       targets[target][1] - retention * (shape[0] + shape[1]))
            needs_pooling += int(min(margins) < 0)
            for k, margin in enumerate(margins, 1):
                # Multiplying by a negative number reverses interval endpoints.
                balances[target][k] += count * margin * (lower if margin >= 0 else upper)
            allocations += 1
        assert all(quantity <= frequency for quantity in assigned.values())
        classes += len(assigned)
        inputs += len(consumed)

    assert seen and all(min(row) > 0 for row in balances)
    minima = [min(row[k] for row in balances) for k in range(3)]
    return dict(exponent=str(exponent), decimal=float(exponent), types=len(shapes),
                rules=len(seen), input_records=inputs, output_classes=classes,
                allocations=allocations, allocations_requiring_pooling=needs_pooling,
                least_advance=str(least_advance),
                floors_of_minimum_count_and_shape_balances=[v.numerator // v.denominator
                                                            for v in minima])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--characters", action="store_true",
                        help="Reconstruct every physical rule independently with Pauli characters.")
    parser.add_argument("certificate", nargs="?", type=Path,
                        default=Path(__file__).with_name("pooled-profile-certificate.json"))
    args = parser.parse_args()
    file = args.certificate
    print(json.dumps(verify(file.resolve().parent, json.loads(file.read_bytes()),
                            characters=args.characters), indent=2))
