#!/usr/bin/env python3
"""List the Lean axioms inherited by imported problem statements."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TYPE_PROBE = """
/-! Axiom audit of the imported problem types. -/
open Lean Elab Command in
elab "#auditImportedType " probe:ident target:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo target
  let info ← getConstInfo name
  let sort ← liftTermElabM <| Meta.inferType info.type
  liftCoreM <| addDecl <| .defnDecl {
    name := probe.getId, levelParams := info.levelParams, type := sort,
    value := info.type, hints := .opaque, safety := .safe }
"""


def output(command, cwd, timeout):
    result = subprocess.run(
        command, cwd=cwd, text=True, encoding="utf-8", errors="replace",
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout,
    )
    if result.returncode:
        raise RuntimeError(f"{command[0]} exited with {result.returncode}\n{result.stdout[-4000:]}")
    return result.stdout


def axioms_from_report(report, name):
    prefix = re.escape(f"'{name}'")
    if re.search(prefix + r" does not depend on any axioms", report):
        return set()
    match = re.search(prefix + r" depends on axioms: \[([^\]]*)\]", report, re.S)
    if match is None:
        raise RuntimeError(f"No axiom report for {name}\n{report[-4000:]}")
    return {axiom.strip() for axiom in match.group(1).split(",") if axiom.strip()}


def audit(ids, root):
    catalog = json.loads((root / "data/catalog.json").read_text(encoding="utf-8"))
    registered = {problem["id"]: problem for problem in catalog["problems"]}
    targets = []
    for problem_id in dict.fromkeys(ids):
        entry = registered.get(problem_id)
        if not entry or not entry.get("module") or not entry.get("decl"):
            raise ValueError(f"No imported catalogue declaration for {problem_id}")
        targets.append(entry)

    checkout = Path(os.environ.get("OMA_FC", root / ".oma/formal-conjectures")).resolve()
    expected = catalog["meta"]["upstreamCommit"]
    actual = output(["git", "rev-parse", "HEAD"], checkout, 30).strip()
    if actual != expected:
        raise RuntimeError(f"Formal Conjectures is at {actual}, expected {expected}")

    modules = sorted({target["module"] for target in targets})
    output(["lake", "build", *modules], checkout, 1200)
    lines = [f"import {module}" for module in modules]
    lines.append(TYPE_PROBE)
    probes = []
    for index, target in enumerate(targets):
        name = f"omaImportedStatement{index}"
        probes.append((target["id"], name))
        lines.append(f"#auditImportedType {name} _root_.{target['decl']}")
        lines.append(f"#print axioms {name}")

    with tempfile.TemporaryDirectory(prefix="oma-statement-audit-") as temporary:
        probe = Path(temporary) / "StatementAudit.lean"
        probe.write_text("\n".join(lines) + "\n", encoding="utf-8")
        report = output(["lake", "env", "lean", str(probe)], checkout, 120)

    needs_review = False
    for problem_id, name in probes:
        axioms = axioms_from_report(report, name)
        extra = axioms - STANDARD_AXIOMS
        needs_review |= bool(extra)
        detail = ", ".join(sorted(extra)) if extra else "no additional axioms"
        print(f"{problem_id}\t{detail}")
    return int(needs_review)


def main():
    parser = argparse.ArgumentParser(
        description="Audit the types of imported problems at the pinned Formal Conjectures commit.",
        epilog="The report includes any intended answer placeholders. Exit 1 means additional "
        "axioms were found, and exit 2 means the audit could not run.",
    )
    parser.add_argument("problem_id", nargs="+", help="Exact ID from data/catalog.json")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    try:
        return audit(args.problem_id, root)
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired) as error:
        print(error, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
