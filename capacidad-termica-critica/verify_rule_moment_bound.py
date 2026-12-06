"""Check which near-threshold moment exponents the fixed physical rules dissipate.

The rule table and the high-precision power intervals are the same ones used
to certify the constructive optical rate. This check uses every native leaf,
including leaves that the constructive certificate does not allocate.
"""
import json
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path

from verify_collective_syndrome_rate import power_interval
from verify_joint_fidelity import physical_records


def rule_moment_check(inputs, leaves, upper_exponent):
    # Scale the weakest input to one so every input power increases with s.
    smallest = min(amplitude for _, _, amplitude in inputs)
    sites = [(count, amplitude / smallest) for _, count, amplitude in inputs]
    outputs = [(count, gain / smallest) for count, gain, _ in leaves]
    pending = [(Q(2), upper_exponent, 0)]
    pieces = max_depth = 0
    worst_upper = Q(0)
    while pending:
        left, right, depth = pending.pop()
        input_lower = sum(count * power_interval(a, left)[0] for count, a in sites)
        output_upper = sum(count * power_interval(g, right if g >= 1 else left)[1]
                           for count, g in outputs)
        assert input_lower > 0
        upper = output_upper / input_lower
        if upper <= Q(99, 100):
            pieces += 1
            max_depth = max(max_depth, depth)
            worst_upper = max(worst_upper, upper)
        else:
            if depth >= 16:
                raise ValueError(f"Uncertified interval {left} to {right}")
            middle = (left + right) / 2
            pending.extend(((left, middle, depth + 1), (middle, right, depth + 1)))
    return pieces, max_depth, worst_upper


def verify(root):
    certificate = json.loads((root / "joint-fidelity-certificate.json").read_bytes())
    raw = (root / certificate["catalogue"]).read_bytes()
    assert sha256(raw).hexdigest() == certificate["catalogue_sha256"]
    catalogue = json.loads(raw)
    rules = {str(i): {"kind": "catalogue", "index": i} for i in range(len(catalogue["rules"]))}
    for key, entry in certificate["rules"].items():
        if key in rules:
            assert rules[key] == entry
        rules[key] = entry
    active = set(certificate["rules"])
    totals = {"all_rules": len(rules), "active_rules": len(active), "intervals": 0,
              "max_depth": 0, "positive_native_classes": 0}
    for key, entry in rules.items():
        inputs, leaves = physical_records(catalogue, entry, False)
        # Active rules get a stronger endpoint, which also proves the common bound.
        endpoint = Q(111, 32) if key in active else Q(55, 16)
        intervals, depth, _ = rule_moment_check(inputs, leaves, endpoint)
        totals["positive_native_classes"] += len(leaves)
        totals["intervals"] += intervals
        totals["max_depth"] = max(totals["max_depth"], depth)
    return totals


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print(json.dumps(verify(Path(__file__).resolve().parent), indent=2))
