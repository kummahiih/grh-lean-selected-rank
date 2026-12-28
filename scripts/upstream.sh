#!/usr/bin/env bash
# Resolve the exact, clean source used for both editions.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
rev=72fead102f663d5c7a407964a13dc0cf9d977207
repo=${GRH:-"$root/.work/grh-lean"}
if [[ ! -e "$repo" && -z ${GRH:-} ]]; then
  mkdir -p "$root/.work"
  git init -q "$repo"
  git -C "$repo" remote add origin https://github.com/lsernau/grh-lean.git
  git -C "$repo" fetch --no-tags --depth=1 origin "$rev" >&2
  git -C "$repo" checkout -q --detach "$rev"
fi
repo=$(cd "$repo" && pwd)
[[ $(git -C "$repo" rev-parse HEAD) == "$rev" ]] || { echo "Expected grh-lean at $rev" >&2; exit 1; }
git -C "$repo" diff --exit-code "$rev" -- grh grh-compact >&2
for project in grh grh-compact; do
  cmp "$root/lean-toolchain" "$repo/$project/lean-toolchain" >&2
  [[ -z $(git -C "$repo" ls-files --others -- "$project/src") ]] ||
    { echo "Untracked files in $project/src" >&2; exit 1; }
done
printf '%s\n' "$repo"
