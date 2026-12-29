#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
lake env leanchecker -v SelectedRank Sharpness Bounds Sieve
names=(SelectedRank.completion SelectedRank.finish SelectedRank.selected_rank SelectedRank.slack
       SelectedRank.budget_iff SelectedRank.unbounded_without_floor
       SelectedRank.original_bounds SelectedRank.earlier_stop
       SelectedRank.sieve_equation SelectedRank.sieve_sum SelectedRank.sieve_coset_hits
       SelectedRank.sieve_coset_sum SelectedRank.sieve_weighted_sum)
{
  printf 'import Sharpness\nimport Bounds\nimport Sieve\n'
  printf '#print axioms %s\n' "${names[@]}"
} | lake env lean --stdin | python3 scripts/check-axioms.py "${names[@]}"
