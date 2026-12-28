#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build SelectedRank Sharpness
lake env leanchecker -v SelectedRank Sharpness
names=(SelectedRank.completion SelectedRank.finish SelectedRank.slack
       SelectedRank.budget_iff SelectedRank.unbounded_without_floor)
{
  echo 'import Sharpness'
  printf '#print axioms %s\n' "${names[@]}"
} | lake env lean --stdin | python3 scripts/check-axioms.py "${names[@]}"
