#!/usr/bin/env bash
# Install the pinned Linux x86-64 binary in the job's temporary directory.
set -euo pipefail
test "$(cat lean-toolchain)" = leanprover/lean4:v4.35.0
test "$(uname -sm)" = "Linux x86_64"
asset=lean-4.35.0-linux.tar.zst
sha=7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d
cd "${RUNNER_TEMP:?}"
curl --proto '=https' --proto-redir '=https' -fsSL --retry 4 \
  "https://github.com/leanprover/lean4/releases/download/v4.35.0/$asset" -o "$asset"
printf '%s  %s\n' "$sha" "$asset" | sha256sum --check
tar --zstd -xf "$asset"
rm -- "$asset"
echo "$PWD/lean-4.35.0-linux/bin" >> "${GITHUB_PATH:?}"
