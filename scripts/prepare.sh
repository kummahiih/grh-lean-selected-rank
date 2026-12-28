#!/usr/bin/env bash
# Prepare an isolated modified edition. This step does not run Lean.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
which=${1:?expected readable or compact}
out=${2:?supply a new destination}
case "$which" in
  readable)
    src=grh
    removed='mainAmount_nonneg|le_mainAmount|directionAmount_mem_Icc|jetSize_sub_primeSum_mem_Icc|primeSum_mem_Icc|primeSum_le|lambdaKResidueClass_mul_posPart_le_ite'
    main=src/New/Reduction/MainInequality.lean ;;
  compact)
    src=grh-compact
    removed='abs_mainHeight_add_remainder_le'
    main=src/New/Main.lean ;;
  *) exit 2 ;;
esac
repo=$("$root/scripts/upstream.sh")
mkdir -- "$out"
git -C "$repo" archive 72fead102f663d5c7a407964a13dc0cf9d977207:"$src" | tar -xf - -C "$out"
cd "$out"
patch --batch --forward --fuzz=0 -p1 < "$root/upstream-patches/$which.patch"
cp "$root/proofs/SelectedRank.lean" src/New/
if [[ $which == readable ]]; then
  sed '1s/^import RelativeIndex$/import New.Reduction.Lattices.TwistedLattice/' \
    "$root/proofs/Untwisted.lean" > src/New/Untwisted.lean
  grep -q '^lemma jetSize_mem_Icc ' src/New/Reduction/PrimeSums.lean
else
  cp "$root"/proofs/{CompactFloor,CompactIndex}.lean src/New/
fi
if grep -rEn --include='*.lean' "\\b($removed)\\b" src; then
  echo 'A removed name is still referenced.' >&2
  exit 1
else
  test "$?" -eq 1
fi
grep -q 'SelectedRank.finish' "$main"
for f in src/Main.lean src/Statements.lean scripts/PrintAxioms.lean lakefile.toml lake-manifest.json lean-toolchain; do
  cmp "$f" "$repo/$src/$f"
done
printf 'Prepared %s at %s. No Lean compilation in this step.\n' "$which" "$PWD"
