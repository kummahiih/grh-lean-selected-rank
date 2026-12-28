#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build SelectedRank Sharpness Bounds
lake env leanchecker -v SelectedRank Sharpness Bounds
names=(SelectedRank.completion SelectedRank.finish SelectedRank.slack
       SelectedRank.budget_iff SelectedRank.unbounded_without_floor
       SelectedRank.original_bounds SelectedRank.earlier_stop)
{
  printf 'import Sharpness\nimport Bounds\n'
  printf '#print axioms %s\n' "${names[@]}"
} | lake env lean --stdin | python3 scripts/check-axioms.py "${names[@]}"
