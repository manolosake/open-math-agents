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
