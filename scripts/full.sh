#!/usr/bin/env bash
# Build the modified edition all the way through Main and check the reports.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
which=${1:?supply readable or compact}
out=${2:?supply a new destination}
"$root/scripts/prepare.sh" "$which" "$out"
cd "$out"
case "$which" in
  readable)
    modules=(New.SelectedRank New.Untwisted New.Reduction.PrimeSums New.Reduction.MainInequality)
    names=(New.TwistedLattice.untwisted_floor New.star_inequality) ;;
  compact)
    modules=(New.SelectedRank New.CompactFloor New.CompactIndex New.Endgame.ShortAndEnough New.Endgame.LongForms)
    names=(compact_selected_floor compact_index_floor Data.selected_floor star_inequality) ;;
  *) exit 2 ;;
esac
names+=(SelectedRank.completion SelectedRank.finish riemannHypothesis riemannZeta_eq_zero_re
        LFunction_ne_zero_of_half_lt_re LFunction_eq_zero_re LFunction_eq_zero_re_of_isPrimitive)
lean --version
lake exe cache get
df -h .
lake build
for mod in "${modules[@]}" New.Main Main; do lake env leanchecker -v "$mod"; done
{
  cat scripts/PrintAxioms.lean
  printf '\n#print axioms %s\n' "${names[@]:0:${#names[@]}-5}"
} | lake env lean --stdin | python3 "$root/scripts/check-axioms.py" "${names[@]}"
