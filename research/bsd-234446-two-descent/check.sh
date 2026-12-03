#!/bin/sh
set -eu
src_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"
cd "$src_dir"
for mod in TwoDescent234446 DescentValuations234446 ReducedCubic234446 DescentPrimeResidues234446 AllDescentValuations234446 ClassGroup234446 ClassGroupPrimeTable234446 ClassGroupRelationNorms234446 ClassGroupPrimeMembership234446 RelationPolynomial234446 ClassGroupRelationResidues234446 ClassGroupPrincipalRelations234446 ClassGroupRationalRelations234446 ClassGroupMatrix234446 ClassGroupModTwo234446 UnitNormDescent IdealNormDescent ValuationIdealSquare RationalPointsModTwo234446 RankCertificate234446 RankFromDoubles ExactTwoDescent234446; do
  if ! lean -j2 -o "$build_dir/$mod.olean" "$mod.lean" > "$build_dir/$mod.log" 2>&1; then
    cat "$build_dir/$mod.log"
    exit 1
  fi
  if grep -Eq 'sorryAx|declaration uses .sorry.' "$build_dir/$mod.log"; then
    cat "$build_dir/$mod.log"
    exit 1
  fi
done
cat "$build_dir/ExactTwoDescent234446.log"

if [ "$#" -eq 1 ]; then
  stoll_dir=$(CDPATH= cd -- "$1" && pwd)
  revision=$(git -C "$stoll_dir" rev-parse HEAD)
  if [ "$revision" != c4c72f486112ab61eca3b1a69135ec06789897f8 ]; then
    echo "Select EllipticCurves revision c4c72f486112ab61eca3b1a69135ec06789897f8." >&2
    exit 1
  fi
  cd "$stoll_dir"
  for mod in EllipticCurves.VariableChange EllipticCurves.Mathlib.Basic EllipticCurves.Mathlib.FractionalIdeal EllipticCurves.Mathlib.SIntegers EllipticCurves.Mathlib.SelmerGroup EllipticCurves.WeakMordellWeil EllipticCurves.MordellWeil; do
    file=$(echo "$mod" | tr . /)
    git diff --quiet HEAD -- "$file.lean"
    mkdir -p "$build_dir/$(dirname "$file")"
    if ! lean -j2 -o "$build_dir/$file.olean" "$file.lean" > "$build_dir/$mod.log" 2>&1; then
      cat "$build_dir/$mod.log"
      exit 1
    fi
  done
  cd "$src_dir"
  lean -j2 UnconditionalRank234446.lean > "$build_dir/complete.log" 2>&1 || { cat "$build_dir/complete.log"; exit 1; }
  cat "$build_dir/complete.log"
  if grep -Eq 'sorryAx|declaration uses .sorry.' "$build_dir/complete.log"; then exit 1; fi
fi
