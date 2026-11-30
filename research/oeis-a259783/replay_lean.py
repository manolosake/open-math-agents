"""Compile the research modules against the same Mathlib revision as the official checker."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile


sources = Path(__file__).resolve().parent / "lean"
pinned_commit = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
if len(sys.argv) != 2:
    raise SystemExit("Usage: python3 replay_lean.py /path/to/formal-conjectures")
checkout = Path(sys.argv[1]).resolve()
head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip()
if head != pinned_commit:
    raise SystemExit(f"Expected formal-conjectures revision {pinned_commit}, found {head}")
lake_paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=checkout, text=True)
paths = [str((checkout / p).resolve()) for p in lake_paths.strip().split(os.pathsep) if p]
lean = subprocess.check_output(["lake", "env", "which", "lean"], cwd=checkout, text=True).strip()
modules = {p.relative_to(sources).with_suffix("").as_posix().replace("/", "."): p for p in sources.rglob("*.lean")}


def dependency_order():
    seen = set()
    order = []

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        for line in modules[name].read_text().splitlines():
            if line.startswith("import "):
                for dependency in line.split()[1:]:
                    if dependency in modules:
                        visit(dependency)
        order.append(name)

    for name in sorted(modules):
        visit(name)
    return order


with tempfile.TemporaryDirectory(prefix="a259783-lean-") as scratch:
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([scratch, *paths]))
    for name in dependency_order():
        source = modules[name].relative_to(sources)
        target = (Path(scratch) / source).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        print(name, flush=True)
        subprocess.run([lean, "-o", str(target), str(source)], cwd=sources, env=env, check=True)
