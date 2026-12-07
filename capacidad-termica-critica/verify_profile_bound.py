"""Check a uniform obstruction for the 429 four-input Bell distillation rules.

Run with Python 3.10+ from the research collection. The optional argument is
the folder containing the two JSON certificates and the original verifier.
Only the search for positive test vectors uses floating point. The certificate
is rechecked using rational numbers and integer comparisons throughout.
"""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import importlib.util
import json
import sys

DEFAULT = Path(__file__).resolve().parent
DIGEST = {
    "collective-syndrome-certificate.json": "224f180e3fe52d25d511d92bedaffd7d043d4eb97df0be92316951024b4b87f5",
    "joint-fidelity-certificate.json": "c44c05a37b689ca0a69e9b43b3c225b6b470cdf9fd1accd9ffeb2defb7a3fcec",
    "verify_collective_syndrome_rate.py": "ad6056515ca6aed26c9c3d52b346601c0579234d4dc53e3af7c6169e10433650",
}


def potential(profile, target=False):
    """Concave quadratic in the two cumulative errors."""
    assert sorted(profile) == list(profile) and min(profile) >= 0 and sum(profile) == 1
    first, second = profile[0], profile[0] + profile[1]
    x, y = first - Q(13, 50), second - Q(14, 25)
    value = 1 + Q(2, 5)*(x+y) - Q(9, 2)*x*x + x*y - Q(3, 5)*y*y
    assert value > 0
    if target:
        dx, dy = Q(2, 5) - 9*x + y, Q(2, 5) + x - Q(6, 5)*y
        assert min(dx, dy, value - dx*first - dy*second) >= 0
    return value


def boundary_pair(state, count):
    """Keep zero and signed derivatives too, in the same transcript order."""
    mass, slope = state
    total = sum(mass)
    k = max(range(4), key=mass.__getitem__)
    assert total > 0 and 2*mass[k] <= total
    if 2*mass[k] == total:
        assert sum(m == mass[k] for m in mass) == 1
        profile = tuple(sorted(Q(2*mass[j], total) for j in range(4) if j != k))
        yield count, Q(2*slope[k] - sum(slope), total), profile


def derivatives(engine, catalogue, rule, program):
    """Read out every column of the linear derivative separately."""
    def response(amplitudes):
        trial = dict(rule, amplitudes=amplitudes, unit=1)
        demand, leaves = engine.physical_rule(catalogue["types"], program, trial, aggregate=False)
        assert demand == [(idx, Q(1, 4), Q(a)) for idx, a in zip(rule["inputs"], amplitudes)]
        return leaves

    base = response([1]*4)
    plus = [response([1+int(i == j) for i in range(4)]) for j in range(4)]
    assert all(len(row) == len(base) for row in plus)
    for k, (prob, gain, w) in enumerate(base):
        assert all(row[k][0] == prob and row[k][2] == w for row in plus)
        coefficients = tuple(row[k][1] - gain for row in plus)
        assert min(coefficients) >= 0 and sum(coefficients) == gain
        if gain > 0:
            yield prob, potential(w), coefficients


def test_vector(inputs, outputs):
    """Numerical search only. Any four positive integers may be tried."""
    v = [1.0]*4
    raw = [(float(p), float(h), tuple(map(float, row))) for p, h, row in outputs]
    for _ in range(22):
        y = [0.0]*4
        for p, h, row in raw:
            a = p*(sum(x*t for x, t in zip(row, v))/h)**2.6
            for i in range(4):
                y[i] += a*row[i]
        w = [float(h)*x**(1/2.6) for h, x in zip(inputs, y)]
        v = [x/max(w) for x in w]
    return tuple(round(x*100000) for x in v)


def verify(directory):
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for filename, expected in DIGEST.items():
        assert sha256((directory/filename).read_bytes()).hexdigest() == expected
    path = directory/"verify_collective_syndrome_rate.py"
    spec = importlib.util.spec_from_file_location("bell_tree", path)
    engine = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(engine)
    engine.read_pair = boundary_pair
    cat = json.loads((directory/"collective-syndrome-certificate.json").read_bytes())
    cert = json.loads((directory/"joint-fidelity-certificate.json").read_bytes())
    rules = [(r, cat["programs"][r["program"]]) for r in cat["rules"]]
    rules += [(e["rule"], e["program"]) for e in cert["rules"].values() if e["kind"] == "four"]
    assert len(rules) == 429
    h = [potential(tuple(Q(x, 10000) for x in z), True) for z in cat["types"]]
    max_one = max_end = Q(0)
    records = 0
    for r, (rule, program) in enumerate(rules):
        costs = [h[i] for i in rule["inputs"]]
        outputs = list(derivatives(engine, cat, rule, program))
        records += len(outputs)
        v = test_vector(costs, outputs)
        assert len(v) == 4 and min(v) > 0
        total = [Q(0)]*4
        first = [Q(0)]*4
        for prob, value, row in outputs:
            d = sum(a*b for a, b in zip(row, v))
            for i, entry in enumerate(row):
                if entry == 0:
                    continue
                weight = 4*prob*entry
                ratio = d*costs[i]/(v[i]*value)
                assert ratio > 0
                _, upper = engine.power_interval(ratio, Q(13, 5))
                assert upper**5 >= ratio**13
                first[i] += weight
                total[i] += weight*upper
        assert max(first) < Q(31, 100), r
        assert max(total) < Q(9993, 10000), r
        max_one = max(max_one, max(first))
        max_end = max(max_end, max(total))
    return {"rules": len(rules), "columns": 4*len(rules), "records": records,
            "max_at_one_display": float(max_one), "max_at_18_over_5_display": float(max_end),
            "strict_uniform_bound": "9993/10000"}


if __name__ == "__main__":
    print(json.dumps(verify(Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT), indent=2))
