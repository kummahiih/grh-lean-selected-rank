#!/usr/bin/env bash
# Independent test of relative selection on the unmodified readable project.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
repo=$("$root/scripts/upstream.sh")
(cd "$repo/grh" && lake exe cache get)
names=(New.TwistedLattice.select_images New.TwistedLattice.compare_images
       New.TwistedLattice.round_loss New.TwistedLattice.untwisted_floor
       New.Data.index_full_source New.Data.selected_inequality)
"$root/proofs/check-full.sh" "$repo/grh" --application |
  python3 "$root/scripts/check-axioms.py" "${names[@]}"
