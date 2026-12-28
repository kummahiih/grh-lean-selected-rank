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

## Attribution

The repository retains its [MIT license](LICENSE).
The original scalar comparison is from [the paper repository](https://github.com/kummahiih/python-lattice-filtration-equations/tree/c67df1e0bfd1c01d61d811017e65846248f4101f/research/upstream)
under [its MIT notice](licenses/paper-MIT.txt).
