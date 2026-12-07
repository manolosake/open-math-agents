"""Check that the constructive certificate only alters allowed amplitudes and flows."""
import json
from pathlib import Path

BASE = Path(__file__).resolve().parent


def load(name):
    return json.loads((BASE / name).read_bytes())


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    catalogue = load("collective-syndrome-certificate.json")
    earlier = load("joint-fidelity-certificate.json")
    new = load("rate-59167-16384.json")
    assert new["exponent"] == [59167, 16384]
    assert new["catalogue"] == "collective-syndrome-certificate.json"
    assert all(0 <= j < len(catalogue["types"]) for j in new["types"])

    def signature(entry):
        if entry["kind"] == "catalogue":
            r = catalogue["rules"][entry["index"]]
            p = catalogue["programs"][r["program"]]
        else:
            assert entry["kind"] == "four"
            r, p = entry["rule"], entry["program"]
        return r["inputs"], r["frames"], p

    allowed = [signature({"kind": "catalogue", "index": i})
               for i in range(len(catalogue["rules"]))]
    allowed.extend(signature(e) for e in earlier["rules"].values() if e["kind"] == "four")
    assert len(allowed) == 429
    parents = set()
    for entry in new["rules"].values():
        key = signature(entry)
        assert key in allowed
        parents.add(allowed.index(key))
    print(json.dumps({"instances": len(new["rules"]), "distinct_templates_used": len(parents),
                      "catalogue_profiles": len(catalogue["types"])}, indent=2))


if __name__ == "__main__":
    main()
