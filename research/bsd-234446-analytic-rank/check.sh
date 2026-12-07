#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
rank="$here/../bsd-234446-two-descent"
stoll=$(CDPATH= cd -- "${1:?provide the EllipticCurves checkout}" && pwd)
pin=c4c72f486112ab61eca3b1a69135ec06789897f8
git -C "$stoll" cat-file -e "$pin^{commit}"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
mkdir -p "$tmp/source" "$tmp/objects"
export LEAN_PATH="$tmp/objects${LEAN_PATH:+:$LEAN_PATH}"
check_module() {
  source_dir=$1
  name=$2
  mkdir -p "$tmp/objects/$(dirname "$name")"
  (cd "$source_dir" && lean -j2 -o "$tmp/objects/$name.olean" "$name.lean") > "$tmp/module.log" 2>&1 || { cat "$tmp/module.log"; exit 1; }
  if grep -Eq 'sorryAx|declaration uses .sorry.' "$tmp/module.log"; then cat "$tmp/module.log"; exit 1; fi
}
while IFS= read -r name; do check_module "$rank" "$name"; done < "$here/rank-modules.txt"
for name in EllipticCurves/VariableChange EllipticCurves/Mathlib/Basic EllipticCurves/Mathlib/FractionalIdeal EllipticCurves/Mathlib/SIntegers EllipticCurves/Mathlib/SelmerGroup EllipticCurves/WeakMordellWeil; do
  mkdir -p "$tmp/source/$(dirname "$name")"
  git -C "$stoll" show "$pin:$name.lean" > "$tmp/source/$name.lean"
  check_module "$tmp/source" "$name"
done
# The two projects define different naive heights in the same namespace.
git -C "$stoll" show "$pin:EllipticCurves/MordellWeil.lean" > "$tmp/source/stoll-original.lean"
sed 's/naiveHeight/stollNaiveHeight/g' "$tmp/source/stoll-original.lean" > "$tmp/source/MordellWeilForBSD.lean"
check_module "$tmp/source" MordellWeilForBSD
sed 's/^import EllipticCurves\.MordellWeil$/import MordellWeilForBSD/' "$rank/UnconditionalRank234446.lean" > "$tmp/source/RankForBSD234446.lean"
check_module "$tmp/source" RankForBSD234446
while IFS= read -r name; do check_module "$here/dependencies" "$name"; done < "$here/analytic-modules.txt"
check_module "$here" ArithmeticAnalytic234446
for name in model234446_rank_four weakBSD234446_iff_central_value_and_moment weakBSD234446_iff_second_derivative; do
  grep -F "'LeftToSolve.BSD.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/module.log"
done

for name in CentralWindingSeries234446 CentralWindingMellin234446 WeakBSDWinding234446 RealPeriodAGM234446 WeakBSDPeriod234446 CuspidalWinding234446 CuspidalHeckeOrbit234446 BadPrimeDensity; do
  check_module "$here" "$name"
  cat "$tmp/module.log"
done
