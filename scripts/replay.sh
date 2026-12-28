#!/usr/bin/env bash
# Each reduced proof runs in a fresh temporary directory. Mathlib is shared
# only with the pinned Lake project of the corresponding edition.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
case ${1:-} in
  readable) project=grh; checker=check-readable.sh ;;
  compact) project=grh-compact; checker=check-determinant.sh ;;
  reserve) project=grh-compact; checker=check-reserve.sh ;;
  *) echo "Usage: scripts/replay.sh readable|compact|reserve" >&2; exit 2 ;;
esac
repo=$("$root/scripts/upstream.sh")
cd "$repo/$project"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
lean --version
sources=("$root/proofs/$checker")
if [[ $1 != reserve ]]; then sources+=("$root/proofs/SelectedRank.lean"); fi
if [[ $1 == reserve ]]; then sources+=("$root/proofs/CompactReserve.lean"); fi
mapfile -t imports < <(awk '/^import Mathlib\./ {print $2}' "${sources[@]}" | sort -u)
(("${#imports[@]}" > 0))
lake exe cache get "${imports[@]}"
"$root/proofs/$checker" "$repo/$project"
