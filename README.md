# Selected-rank determinant verification

Lean 4.35.0 companion to the [selected-rank paper](https://github.com/kummahiih/python-lattice-filtration-equations/tree/c67df1e0bfd1c01d61d811017e65846248f4101f/paper/selected-rank).
The question is whether a second Gram determinant inequality lets the
final comparison in the shortened Alpöge–Claude argument use the
selected rank without estimating the main height.

## Scalar comparison

With the pinned toolchain and Mathlib, run these commands from this directory.

```bash
lake exe cache get Mathlib.Analysis.SpecialFunctions.Pow.Real
scripts/check-scalars.sh
```

[SelectedRank.lean](proofs/SelectedRank.lean) proves the comparison over
the reals. [Sharpness.lean](proofs/Sharpness.lean) identifies the three
sources of slack, proves the converse for the uniform budget test and
gives counterexamples without the extra lower bound. The script replays
the two modules in the kernel and checks the five axiom lists.
These scalar theorems assume the relevant arithmetic inequalities.

## Full upstream checks

The [readable](upstream-patches/readable.patch) and
[compact](upstream-patches/compact.patch) patches target
[grh-lean at 72fead1](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
Both retain A, B and C. The readable patch removes the seven sign lemmas
while retaining `jetSize_mem_Icc`. The compact patch removes
`abs_mainHeight_add_remainder_le`. The separate application checks the
stronger selection route on the original readable sources.

```bash
scripts/full.sh readable /tmp/selected-readable
scripts/full.sh compact /tmp/selected-compact
scripts/application.sh
```

Use a new destination for each full build. The scripts fetch and check
the pinned checkout in `.work`, or accept an absolute path to a clean
checkout via `GRH`. Full builds can take several hours. For a source-only
check, replace `full.sh` with `prepare.sh`. A successful source check
does not establish downstream compatibility. See [the full runs](https://github.com/kummahiih/grh-lean-selected-rank/actions/workflows/full.yml)
for each project's result.

## Attribution

The repository retains its [MIT license](LICENSE).
The original scalar comparison is from [the paper repository](https://github.com/kummahiih/python-lattice-filtration-equations/tree/c67df1e0bfd1c01d61d811017e65846248f4101f/research/upstream)
under [its MIT notice](licenses/paper-MIT.txt).

The proof adapters and selection lemmas also draw on that revision.
The name `Matrix.fromBlocks` is qualified in `RelativeIndex.lean` to avoid
shadowing by an upstream lemma when the full index definitions are in scope.
The two patches and portions of [Poincare.lean](proofs/Poincare.lean)
adapt the upstream Lean project, copyright 2026 Anthropic, PBC.
The upstream work remains under [Apache 2.0](licenses/Apache-2.0.txt).
See the [readable notice](licenses/grh-NOTICE) and
[compact notice](licenses/grh-compact-NOTICE).
