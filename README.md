# Selected-rank determinant verification

[certXiv v2](https://certxiv.org/abs/certxiv:2612.00210v2) · [Published PDF](https://certxiv.org/pdf/certxiv:2612.00210v2.pdf) · [Verification ZIP for v2](archives/selected-rank-verification-v2.zip?raw=true) · [BibTeX](https://certxiv.org/cite/certxiv:2612.00210v2.bib) · [Plain-English guide](paper/README.md) · [Proof guide](PROOFS.md)

**Start with the [ordered sieve and category equation](paper/README.md#start-with-the-ordered-sieve).**
Row 3 points to 6, 9 and 12. Row 2 already reached 6 and 12, so only 9
is new. Pages 2–4 follow this question from
labels to independent directions and then to the cost of clearing
denominators. Section 9 explains how the arithmetic proof finds a row
that adds enough directions.

**Why does the number of vectors matter?** The shortened Alpöge–Claude
argument compares two estimates. One counts the short vectors we selected.
The other counts every direction in the target space. If the counts differ,
subtracting the estimates leaves a multiple of the main height.

The paper shows that the selected vectors alone give a nonnegative bound
after we account for denominators. Dividing this bound by the smaller
count can only increase the quotient. That lets us compare the two
estimates per selected vector and cancel the main height, whatever its sign.
The [worked example](paper/README.md#two-vectors-in-three-dimensions)
shows why two vectors in a plane suffice for this step.

This simplifies the final comparison in the shortened proof of the Riemann
hypothesis. Lean checks the comparison and the finite sieve identity. The argument still uses
the arithmetic lower bound in Theorem C. It gives no independent proof of
the Riemann hypothesis.

## The comparison

The [source checkout script](scripts/upstream.sh) pins both editions of grh-lean
at `72fead102f663d5c7a407964a13dc0cf9d977207`, Lean 4.35.0 and
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

Write $M$ for the selected rank, $D$ for the target dimension and
$W=V+2\delta$ for the corrected logarithmic bound. For $0\lt M\le D$,
the product formula on the independent family, with the integral pairing
and index conditions below, gives $0\le W$. Thus
$D(H-A)\le W$ implies $M(H-A)\le W$ by multiplication by $M/D$.
Combining this with $V\le M(H-r+E)$ cancels $H$ regardless of its sign.
More generally, allow any real cost $K$ per missing direction and assume
$D(H-A)\le W+(D-M)K$ in place of the long inequality. The same argument gives

$$
r\le E + A + \frac{2\delta}{M}+\frac{(D-M)K}{D}.
$$

With $K=0$ and $A=3E$ this is $r\le 4E+2\delta/M$. Both applications
retain Theorem C. They use $E_0=fa(\log b)^3$ and $E=E_0\log b$.
The stronger selection argument is optional.

## Which edition was checked?

For v2, certXiv [verified 13 default Lean declarations](https://certxiv.org/objects/verifications/job-dc9a3823da0c/RY7567ZNGNL3IR75FYW5UBJFMB/report.json)
at [`88e13c0cb409`](https://github.com/kummahiih/grh-lean-selected-rank/tree/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe).
For [v1](https://certxiv.org/abs/certxiv:2612.00210v1), certXiv
[verified 12](https://certxiv.org/objects/verifications/job-cbaf8588b021/A7BRJZXH3IQZGY2TYJHHPKS5Z2/report.json)
at [`e38634f2af87`](https://github.com/kummahiih/grh-lean-selected-rank/tree/e38634f2af87e9525de9690fab08334c81bb32b2).
Both received TCB-0. The [version table](PROOFS.md#article-and-code-versions)
links each edition to the code it cites and the revision certXiv checked.

The [updated manuscript](paper/selected-rank.pdf) records the successful
readable build listed as pending on page 13 of the published v2 PDF.
See the [updated LaTeX](paper/selected-rank.tex) and [references](paper/references.bib).

## What a default build checks

The default `lake build` compiles the scalar comparison, sharpness,
numerical bounds and [five sieve theorems](proofs/Sieve.lean).
The [replay manifest](certxiv.json) also names the standalone Python
script. The introduction of a quotient, the analytic interpretation
of the prime sum and the stronger fixed-block count are explained in
the paper. The determinant replays and full integrations have their
own commands and [results](PROOFS.md#full-checks-at-the-cited-upstream-revision).

## Reproduce the short checks

Run these commands from the repository root with the pinned Lean and Lake,
Bash, Git and Python 3. The last three commands download the pinned
upstream checkout to `.work` or use a clean checkout specified by an
absolute path in `GRH`. Source excerpts are assembled in temporary directories.

```bash
lake exe cache get Mathlib.Analysis.SpecialFunctions.Pow.Real
scripts/check-scalars.sh
scripts/replay.sh readable
scripts/replay.sh compact
scripts/replay.sh reserve
```

| Check | What Lean proves | What remains an input |
| --- | --- | --- |
| [Scalars](proofs/Bounds.lean) | The sharp completion cost. The original index estimates give $124E$ and $64E$, hence the target $(\log b)^2 E_0$ when $b\gt0$, $\log b\ge128$ and $E_0\ge0$. | Rank, index, length and determinant inequalities. The $8E$ corollary assumes the quantitative earlier stopping estimates. |
| [Readable](proofs/ReadableBound.lean) | The Gram bound with [injectivity on the selected span](proofs/SpanFloor.lean), then $124E$ and $fa(\log b)^5$. The relative selection theorem also returns a family with $\delta\le6ME$ and $r\le16E$. | The original comparison takes a selected family with its length and index certificates. The stronger theorem uses a nonzero source, spread, a large source subspace, a price per translate, short spanning vectors and global injectivity of the trivial lift. Both require admissibility of that lift and Theorem C. |
| [Compact](proofs/CompactBound.lean) | Conjugate determinant control, transfer of clearing matrices at the trivial twist, the corrected lower bound, then $64E$ and the target. | The spaces and lattice are abstract. The hypotheses include the original rank and index estimates, injectivity, trivial level, integral pairing, mixed block positivity, diagonal covolume bounds and Theorem C. |
| [Compact selection](proofs/CompactReserve.lean) | The original stopping rank and a bound on the number of translates times source dimension by $5M\log(1+\eta^{-1})$, using concavity of the logarithm. | Spread with $\eta\gt 0$ and a nonzero source. Here $M$ is the dimension of the selected sum of ranges. Converting that cost to a lattice index requires a separate certificate. |

[SelectedRank.lean](proofs/SelectedRank.lean) contains the comparison.
[Sharpness.lean](proofs/Sharpness.lean) proves the zero-cost comparison as
`SelectedRank.selected_rank` and gives the slack identity and
a necessary and sufficient scalar budget for signed $K$. With $M\lt D$
and the Gram bound omitted, the remainder can exceed any prescribed number.

## What the proof checks cover

The [local transcript](results/lean.txt) records the kernel replays and
axiom lists. The original 51 reports matched the [GitHub run on 28b80e3](https://github.com/kummahiih/grh-lean-selected-rank/actions/runs/52398263379). Five additional reports cover [the sieve](proofs/Sieve.lean) and two cover [prime budgets](proofs/CompactBudget.lean). One further report checks the zero-cost result separately. The [short workflow](.github/workflows/verify.yml) reruns
the checks and tests both source patches. Each named report must be
present. [The checker](scripts/check-axioms.py) accepts only
`propext`, `Classical.choice` and `Quot.sound`. An explicit hypothesis
in a theorem statement will not appear in its axiom report.

The [proof guide](PROOFS.md) compares both final arguments line by line
and records exactly which imports and hypotheses the checks use.

* [Readable extraction](proofs/check-readable.sh) retains every declaration
  of `Heights`, `GramDeterminant` and `TwistedLattice`. It includes proofs
  of the four earlier premises concerning finite places, the product formula,
  conjugates and the empty extension.
* [Compact extraction](proofs/check-determinant.sh) includes the proofs of
  `HeightLe.nonneg` and `one_determinant` and uses the original valuation
  ring. The abstract `CompactSelection.IndexLe` requires a single allowance
  function for all primes, embeddings and permitted twists. For an
  automorphism $\sigma$, the upper bound uses the two diagonal blocks at
  $\sigma$ and $\mathrm{conj}\circ\sigma\circ\mathrm{conj}$. The
  identification of the mixed block with $\sigma(G)$ and positivity of
  the resulting matrix remain arithmetic inputs.
* [Selection extraction](proofs/check-reserve.sh) checks the original
  `exists_few_translates` alongside its strengthened version.

These checks change imports and reconstruct parts of the instance and
simplifier environment. They do not certify downstream compilation.

## Full upstream checks

```bash
work=$(mktemp -d)
scripts/full.sh readable "$work/readable"
scripts/full.sh compact "$work/compact"
scripts/application.sh
```

The [readable patch](upstream-patches/readable.patch) removes seven
sign lemmas and retains `jetSize_mem_Icc`. The [compact patch](upstream-patches/compact.patch)
removes `abs_mainHeight_add_remainder_le`. Each replaces the final
comparison in an isolated copy, keeps A, B and C, and leaves the public
statements and top-level files unchanged. The replacements use
`SelectedRank.finish` with the upstream scale bounds. The separate
reduced checks derive the numerical bounds $124E$ and $64E$.
To test just the source edits, use `scripts/prepare.sh` with the same arguments and a fresh destination.

The two full builds run Lake through `Main`, replay selected modules and
inspect the axiom lists of the modified argument and the five public
conclusions. The third job runs [check-full.sh](proofs/check-full.sh)
with `--application` against the original readable import graph. It tests
the stronger [Poincaré application](proofs/Poincare.lean) separately.
Both replacements passed through `Main`. The readable application also passed.
See the [three build records](results/full.txt) and the [revision guide](PROOFS.md#full-checks-at-the-cited-upstream-revision).
The full jobs can take several hours. Consult each
[full job result](https://github.com/kummahiih/grh-lean-selected-rank/actions/runs/52396594894)
at `60678d2` or [later full runs](https://github.com/kummahiih/grh-lean-selected-rank/actions/workflows/full.yml).
Only a successful full job establishes the corresponding integration.

## Attribution

The repository retains its [MIT license](LICENSE).
The [manuscript and calculations](paper/), original scalar comparison,
readable proof adapters, relative selection and compact span argument
retain the [original MIT copyright and permission notice](licenses/paper-MIT.txt).
Here `Matrix.fromBlocks`
is qualified in [RelativeIndex.lean](proofs/RelativeIndex.lean) to avoid
shadowing by an upstream lemma.

The two patches and portions of [Poincare.lean](proofs/Poincare.lean)
and [CompactReserve.lean](proofs/CompactReserve.lean) adapt the upstream
Lean project, copyright 2026 Anthropic, PBC. The upstream work remains
under [Apache 2.0](licenses/Apache-2.0.txt). See the
[readable notice](licenses/grh-NOTICE) and [compact notice](licenses/grh-compact-NOTICE).
