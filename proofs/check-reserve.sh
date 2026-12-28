#!/usr/bin/env bash
# Compact selection, first unmodified, then paying for the chosen span only.
set -euo pipefail
proof=$(cd "$(dirname "$0")" && pwd)
cd "${1:?supply grh-compact/}"
rev=72fead102f663d5c7a407964a13dc0cf9d977207
test "$(git rev-parse HEAD)" = "$rev"
git diff --exit-code "$rev" -- src lake-manifest.json lakefile.toml lean-toolchain
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT
base=src/Lib/General/LinearAlgebra/Base.lean
src=src/New/Heights/OneDeterminant.lean
{
  sed -n '/^import Mathlib/p' "$proof/CompactReserve.lean"
  echo 'noncomputable section'
  echo 'open Finset Module LinearMap Submodule'
  sed -n '65,70p' "$base"
  echo 'section'
  sed -n '84,111p' "$src"
  echo end
  sed '/^import /d' "$proof/CompactReserve.lean"
  echo end
} > "$root/ReplaySelection.lean"
names=(SelectedRank.rank_price exists_few_translates SelectedRank.exists_few_translates_by_rank)
{
  echo 'import ReplaySelection'
  printf '#print axioms %s\n' "${names[@]}"
} > "$root/Check.lean"
lake env bash -eu -c '
  root=$1
  export LEAN_PATH="$root:$LEAN_PATH"
  cd "$root"
  opts=(-R "$root" --tstack=400000 -DmaxHeartbeats=4000000 -DmaxSynthPendingDepth=3
        -DautoImplicit=false -DrelaxedAutoImplicit=false)
  lean "${opts[@]}" -o ReplaySelection.olean ReplaySelection.lean
  leanchecker -v ReplaySelection
  lean "${opts[@]}" Check.lean
' replay "$root" | python3 "$proof/../scripts/check-axioms.py" "${names[@]}"
