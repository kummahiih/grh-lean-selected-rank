# From the sieve to the Lean proofs

[Article and code versions](#article-and-code-versions) · [Finite checks](paper/verify.py) · [Lean transcript](results/lean.txt) · [Upstream source locations](#upstream-source-locations)

Row 3 adds one target after row 2. In a vector space the corresponding
count is the dimension of the new row's image modulo the old span.
In the arithmetic argument this gives a list of $M$ independent forms
in a space of dimension $D$. The key question is what that list can
tell us before anyone adds the remaining $D-M$ vectors.

## What to check

The [finite checks](paper/verify.py) test the category equation on all
4,096 label sets, count the independent directions in five shifts and
check the two inclusion paths on axes 27 and 75. The arrows record which
maps to compose. The matrices establish that the composites agree and
give the index. Compare the [expected output](paper/expected-output.txt).
The general proofs are in the paper. These calculations are finite tests.

Write $H$ for the main height, $r$ for the weighted remainder and $E$ for
the error per form. Put $W=V+2\delta$, where $V$ bounds the logarithm of
the squared volume and $\delta$ covers the logarithmic index. For
$0\lt M\le D$ the comparison is

```math
H-3E\le\frac{W}{D}\le\frac{W}{M}\le H-r+E+\frac{2\delta}{M}.
```

Theorem C gives the first inequality using a completed basis. The middle
one follows from $W\ge0$ on the original list. Shortness gives the last.
Subtracting $H$ gives $r\le4E+2\delta/M$.

| Question | Lean proof | What the proof assumes |
| --- | --- | --- |
| How does the height cancel? | [SelectedRank](proofs/SelectedRank.lean) proves `completion` and `finish`. | The rank, shortness and two lower bounds. With a cost $K$ per missing direction the extra term is $(D-M)K/D$. |
| Is that cost sharp? | [Sharpness](proofs/Sharpness.lean) proves `slack`, `budget_iff` and `unbounded_without_floor`. | Real scalar inputs. For $M\lt D$, dropping $W\ge0$ permits arbitrarily large remainders. |
| Why is $W\ge0$ in the readable edition? | [SpanFloor](proofs/SpanFloor.lean) proves `untwisted_floor_on_span` with an empty auxiliary list. [Untwisted](proofs/Untwisted.lean) uses global injectivity in the patch. | Independence, injectivity on the span for the first proof, permission to use twist one at each prime, the twisted lattice with its integral pairing, and index and volume bounds. |
| Why is $W\ge0$ in the compact edition? | [CompactIndex](proofs/CompactIndex.lean) transfers the clearing matrices. [CompactFloor](proofs/CompactFloor.lean) applies `one_determinant` on the span with the same lift twice. | Independence, injectivity of the lift, integral pairings, uniform index allowances and a bound on every conjugate of the Gram determinant. |
| Where do the constants come from? | [Bounds](proofs/Bounds.lean) proves `original_bounds`. [ReadableBound](proofs/ReadableBound.lean) gives $124E$ and [CompactBound](proofs/CompactBound.lean) gives $64E$. | Each application takes its own selected list, rank and index estimates, scales and Theorem C. Readable uses individual length bounds. Compact uses diagonal volume bounds, positivity of the mixed block matrix and trivial level of twist one. |

At a prime, the two inputs to the pairing use embeddings $j$ and
$j\circ c$, with $c$ complex conjugation. Each clearing determinant
uses the same allowance at that prime. This accounts for $2\delta$.
At infinity the two diagonal estimates use $\sigma$ and $c\sigma c$.
The [compact proof of the conjugate bound](proofs/CompactBound.lean#L10-L23)
shows why the uniformity matters.

### Why the compact charge is nonnegative at a prime

The original compact certificate bounds every finite subsum of a sequence
on the natural numbers. At each prime choose an embedding and twist one.
An integral clearing matrix has integral determinant, so its local norm is
at most one. Since the exponential of the negative charge is at most that
norm, the charge is nonnegative. Now take the finite sums over prime sets.
For the converse, extend a prime budget by zero. Every finite sum reduces
to a sum over the primes in that set, and all clearing witnesses are retained.

[CompactBudget](proofs/CompactBudget.lean) checks both steps with
`prime_budget_nonneg` and `index_iff_prime_budget`. The latter uses
`levelNorm 1 = 1` and constructs the embedding. It makes no sign claim
at nonprimes. This is a reduced replay. The full compact replacement
already works with the original certificate.

## From the category equation to the sum over primes

[Sieve.lean](proofs/Sieve.lean) gives five theorems with ordinary Mathlib
imports. The first is the equation of §1 on flat labels. A flat term has
the same two label sets and no arrows, so equality reduces to equality
of finite sets. The next theorem splits the price of a row into its default
price and the change on its intersection with a designated set.

For the other three results take a homomorphism $\pi$ of groups with
finite kernel $K$ and a finite subset $A$ of the fibre over $c$.
A translate $gK$ meets $A$ in all of $A$ if $\pi(g)=c$ and misses it
otherwise. The last theorem, `sieve_weighted_sum`, sums the price change
with arbitrary real weights. In §§9.2–9.3 take reduction of units for
$\pi$, $K=T_a$, $A=T_b$, $c=-1$ and $g(\nu)=[-\nu]$. The paper proves
the residue criterion, including the convention for nonunits, and
computes the centered prime sum. The [Python script](paper/verify.py)
checks the coefficients independently on 1,620 cases.

## Before and after

Each table follows `star_inequality` in the original source. Both
patches keep Theorems A, B and C. Put $B=\log b$, $E_0=faB^3$,
$E=BE_0$ and $h=H-r+E$. The selected count `n` is $M$ in both
editions. The rank estimate $(1-4/b^2)D\le M$ gives $D\le2M$ at these
scales. Each patch writes $\delta\le DJ$ and uses `SelectedRank.finish`
to reach $r\le4E+4\lvert J\rvert\le BE$. The separate proof of
`original_bounds` uses $B\ge128$ to exhibit the numerical constants.

### Readable edition

In `grh/src/New/Reduction/MainInequality.lean`, `targetDim` is $D$,
`mainAmount` is $H$ and `m * totalRemainder` is $r$.
See the [readable patch](upstream-patches/readable.patch).

| Lines | Original step | Revised step |
| --- | --- | --- |
| `87–101` | B gives positive dimension and enough translates. A gives short generators. | Keep these estimates and `logNormSq` equal to $h$. |
| `102–113` | Extract a basis of the span of the short images. | Keep the same list and both rank bounds. |
| `114–119` | Apply Hadamard at every automorphism. | Keep $V=Mh$. |
| `120–129` | Bound the index by $DJ$ with $J=10\log(1+2b^2)E_0$. | Reuse this index certificate for both determinants. |
| `130–134` | C gives $D(H-3E)\le W$. | Keep C. Check that twist one is allowed and apply `untwisted_floor` to get $W\ge0$. |
| `135–141` | Use $H\ge0$ to enlarge $M(H+E)$ to $D(H+E)$ and obtain $Mr\le4DE+2\delta$. | Use $W/D\le W/M$ to get $Mr\le4ME+2\delta$. |
| `142–156` | Use $D\le2M$ on the entire error and divide by $M$. | Apply the factor of two only to the index contribution and use the scale estimate. |

The patch removes seven lemmas in `grh/src/New/Reduction/PrimeSums.lean`.
They are `lambdaKResidueClass_mul_posPart_le_ite`, `primeSum_le`,
`primeSum_mem_Icc`, `jetSize_sub_primeSum_mem_Icc`, `directionAmount_mem_Icc`,
`le_mainAmount` and `mainAmount_nonneg`. It keeps `jetSize_mem_Icc`,
used at `grh/src/New/UpperBound/Size/ArchimedeanSize.lean#L321`.

### Compact edition

In `grh-compact/src/New/Main.lean`, `rowDim` is $D$,
`mainHeight` is $H$ and `m * remainder` is $r$.
See the [compact patch](upstream-patches/compact.patch).

| Lines | Original step | Revised step |
| --- | --- | --- |
| `121–127` | A and B give the list, rank, $V=Mh$ and $\delta\le DJ$ with $J=5\log(1+b^2)E_0$. | Keep the same witnesses. Independence also gives $M\le D$. |
| `128–131` | Bound $-h$ by $b^2x^{99}$ using an absolute bound on the height and remainder. | Apply `Data.selected_floor` to the same list to get $W\ge0$. |
| `132–134` | Use C and rewrite $Mh$ as $Dh+(D-M)(-h)$. | Keep C in the form $D(H-3E)\le W$ with $V=Mh$. |
| `135–141` | Bound the missing term by $4Dx^{99}$ and insert the index estimate. | Compare $W/D$ with $W/M$ and use $D\le2M$ for the index. |
| `142–145` | Divide by $D$ and cancel $H$. | Cancel $H$ at rank $M$ and apply the scale estimate. |

The patch removes `Data.abs_mainHeight_add_remainder_le` from
`grh-compact/src/New/Endgame/ShortAndEnough.lean#L72-L82`.
The next step in each edition still calls `star_inequality`.

## Optional selection arguments

- [RelativeIndex](proofs/RelativeIndex.lean) combines the old and new
  clearing matrices in a triangular block matrix. `reserve_average`
  keeps the unused part of a decreasing price schedule. With a nonzero
  source, spread, a sufficiently large source subspace, matching ranges,
  short spanning vectors and a price per translate, `select_images`
  controls the index in proportion to the rank selected.
  [relative_bound](proofs/ReadableBound.lean#L40-L78) also assumes the
  scale conditions, global injectivity, admissibility of twist one,
  uniform length bounds and C. It gives $\delta\le6ME$ and $r\le16E$.
- [CompactReserve](proofs/CompactReserve.lean) uses concavity to bound
  the translate count times source dimension by $5M\log(1+\eta^{-1})$
  for a nonzero source and spread parameter $\eta\gt0$. Here $M$ is
  the dimension of the sum of the chosen ranges. A separate index
  estimate is needed to turn this count into a denominator bound.
- The fixed block estimate $12E$ is a written argument.
  [earlier_stop](proofs/Bounds.lean#L56-L74) proves the scalar $8E$
  deduction assuming the earlier rank, price, scale and completion
  bounds. Its arithmetic application uses estimates inside C.

## What was checked

The [short workflow](.github/workflows/verify.yml) runs the
[scalar checks](scripts/check-scalars.sh) and [three replays](scripts/replay.sh).
The [recorded transcript](results/lean.txt) uses Lean 4.35.0.

| Check | Reports | Import scope |
| --- | --- | --- |
| Scalars | [8](results/lean.txt#L14-L21) | Real inequalities over Mathlib |
| Sieve | [5](results/lean.txt#L22-L26) | Flat set equation, finite sums and translation of a kernel |
| Readable | [27](results/lean.txt#L29-L67) | [Reduced imports](proofs/check-readable.sh) including the height, Gram and twisted lattice proofs |
| Compact | [16](results/lean.txt#L69-L96) | [Reduced imports](proofs/check-determinant.sh) including `HeightLe.nonneg` and `one_determinant` |
| Compact selection | [3](results/lean.txt#L98-L103) | [Reduced imports](proofs/check-reserve.sh) including the original and strengthened selection lemmas |

The [axiom checker](scripts/check-axioms.py) accepts only `propext`,
`Classical.choice` and `Quot.sound`. The 59 reports leave every
hypothesis in the theorem statements in force.

The [full workflow](.github/workflows/full.yml) tests three separate
claims. For each edition it [prepares an isolated copy](scripts/prepare.sh)
and [builds through Main](scripts/full.sh), checking the modified
argument and five public conclusions. The [application job](scripts/application.sh)
runs [check-full.sh](proofs/check-full.sh) with `--application` on the
unmodified readable import graph to check [Poincare](proofs/Poincare.lean).
Each integration requires its own successful job. The 59 reports cover
only the short checks.

### Article and code versions

certXiv verified both editions at TCB-0 with Lean 4.35.0. The journal
replayed the default targets `SelectedRank`, `Sharpness`, `Bounds` and
`Sieve`. The reduced checks and full builds ran separately.

| Article | Archived files | Proof revision cited in PDF | Revision checked by certXiv | Verification report |
| --- | --- | --- | --- | --- |
| [v2](https://certxiv.org/abs/certxiv:2612.00210v2) | [PDF](https://github.com/kummahiih/grh-lean-selected-rank/blob/b738c6420e2011a7289d6441b3a15de5337eaa4b/paper/selected-rank.pdf) · [LaTeX](https://github.com/kummahiih/grh-lean-selected-rank/blob/b738c6420e2011a7289d6441b3a15de5337eaa4b/paper/selected-rank.tex) | [`f90400a8a6ab`](https://github.com/kummahiih/grh-lean-selected-rank/tree/f90400a8a6ab8f69231b6e7ef05d1abdb1bc981c) | [`88e13c0cb409`](https://github.com/kummahiih/grh-lean-selected-rank/tree/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe) | [13 declarations](https://certxiv.org/objects/verifications/job-dc9a3823da0c/RY7567ZNGNL3IR75FYW5UBJFMB/report.json) |
| [v1](https://certxiv.org/abs/certxiv:2612.00210v1) | [PDF](https://github.com/kummahiih/grh-lean-selected-rank/blob/e38634f2af87e9525de9690fab08334c81bb32b2/paper/selected-rank.pdf) · [LaTeX](https://github.com/kummahiih/grh-lean-selected-rank/blob/e38634f2af87e9525de9690fab08334c81bb32b2/paper/selected-rank.tex) | [`725798693d79`](https://github.com/kummahiih/grh-lean-selected-rank/tree/725798693d7997cc67951f0f37ce80d632d160c8) | [`e38634f2af87`](https://github.com/kummahiih/grh-lean-selected-rank/tree/e38634f2af87e9525de9690fab08334c81bb32b2) | [12 declarations](https://certxiv.org/objects/verifications/job-cbaf8588b021/A7BRJZXH3IQZGY2TYJHHPKS5Z2/report.json) |

The v2 replay checks one additional declaration.
Claim `cost` uses `SelectedRank.completion` for an arbitrary real completion cost.
Claim `rank` uses [SelectedRank.selected_rank](proofs/Sharpness.lean#L10),
its zero-cost corollary with the same rank, shortness and determinant
hypotheses. The inputs to the three full builds are unchanged.

Revision [`b738c6420e20`](https://github.com/kummahiih/grh-lean-selected-rank/tree/b738c6420e2011a7289d6441b3a15de5337eaa4b)
contains the published v2 PDF and LaTeX. The [updated manuscript](paper/selected-rank.pdf)
links to that revision for the proofs and build logs.
Page 13 records the [successful readable replacement](results/full.txt#L6-L28)
that was pending in the published v2 PDF. The journal replay in §8.1 is for v1.

Only paper files differ between the two v1 revisions. The
[prime-budget proof](proofs/CompactBudget.lean) at
`0d5b3ba4a3f88f1eabcf90f16ba823e0e358bcb9` added two reduced reports
without changing the default build, Python checks or full integration inputs.

To compare the evidence, run these commands in a clone with full history.

```bash
git diff --name-status 725798693d79 e38634f2af87
git diff --name-status 60678d248a97 e38634f2af87 -- proofs upstream-patches scripts .github
git diff --name-status e38634f2af87 0d5b3ba4a3f8
git diff --name-status f90400a8a6ab 88e13c0cb409 -- proofs scripts upstream-patches
git diff b738c6420e20 88e13c0cb409 -- paper/selected-rank.tex
```

The Lean files used by the full jobs are unchanged since the first integration.
The compact build uses SelectedRank, CompactFloor and CompactIndex. The
readable application uses RelativeIndex, Untwisted and Poincare. The readable
replacement uses SelectedRank and Untwisted with a modified patch.

### Full checks at the cited upstream revision

The three jobs in [run 52396594894](https://github.com/kummahiih/grh-lean-selected-rank/actions/runs/52396594894)
ran on verification revision `60678d248a979b33d2c01153b40fb407c83b4549`.
Two passed. Each row describes exactly what its own log establishes.

| Test | Result | Scope |
| --- | --- | --- |
| [Compact replacement](https://github.com/kummahiih/grh-lean-selected-rank/actions/runs/52396594894/job/162074225789) | Passed | Built the edited project through `Main`, replayed the selected modules and checked eleven axiom reports. They include `star_inequality` and the five public conclusions. The patch deletes `Data.abs_mainHeight_add_remainder_le`. |
| [Readable application](https://github.com/kummahiih/grh-lean-selected-rank/actions/runs/52396594894/job/162074226312) | Passed | Built the unmodified upstream dependencies used by the Poincaré argument, then replayed the application and checked six reports, including `New.Data.selected_inequality`. This is the optional relative selection proof. |
| [Readable replacement](https://github.com/kummahiih/grh-lean-selected-rank/actions/runs/52396594894/job/162074226229) | Failed on the earlier patch | The proof of admissibility of twist one stopped at a coprimality goal in `MainInequality.lean`. The current patch explicitly unfolds `TameChar.normQ` as in the passing application. See the [new full job at e38634f](https://github.com/kummahiih/grh-lean-selected-rank/actions/runs/52420306473/job/162154278021) for the revised patch. |

**The revised readable replacement passed.** The
[full readable job](https://github.com/kummahiih/grh-lean-selected-rank/actions/runs/52420306473/job/162154278021)
at `e38634f2af87e9525de9690fab08334c81bb32b2` completed all 9,854
build jobs and replayed six modules through `Main`. Nine axiom reports
passed, including `New.star_inequality`, `New.TwistedLattice.untwisted_floor`
and all five public conclusions. Each lists only `propext`, `Classical.choice`
and `Quot.sound`. The [archived excerpts](results/full.txt) retain the
build, kernel replay and axiom lines for all three successful tests.

The [preparation script](scripts/prepare.sh) checks the absence of
`lambdaKResidueClass_mul_posPart_le_ite`, `primeSum_le`,
`primeSum_mem_Icc`, `jetSize_sub_primeSum_mem_Icc`,
`directionAmount_mem_Icc`, `le_mainAmount` and `mainAmount_nonneg`.
It also checks that `jetSize_mem_Icc` remains. The full compact and
readable application inputs are unchanged since their successful runs.
The readable replacement uses the revised patch. The journal's default
project does not run these full jobs.

## Upstream source locations

All paths below are relative to the checkout printed by
[scripts/upstream.sh](scripts/upstream.sh) at revision
`72fead102f663d5c7a407964a13dc0cf9d977207`. Line ranges refer to the
unmodified files. For example, from this repository's root run

```bash
tree=$(scripts/upstream.sh)
sed -n '130,156p' "$tree/grh/src/New/Reduction/MainInequality.lean"
sed -n '121,145p' "$tree/grh-compact/src/New/Main.lean"
```

| Readable input | Source |
| --- | --- |
| Scale inequalities | `grh/src/New/Reduction/Data/Magnitudes.lean#L56-L112` |
| Long order, weights and jets | `grh/src/New/Reduction/Data/AdmissibleData.lean#L214-L264` |
| Height and remainder | `grh/src/New/Reduction/PrimeSums.lean#L62-L73` |
| Constant at modulus one | `grh/src/New/Reduction/Zeros/PrimeError.lean#L151-L168` |
| Weighted remainder | `grh/src/New/Reduction/PrimeSums.lean#L166-L180` |
| Period | `grh/src/New/Reduction/Data/FieldsAndPlaces.lean#L200-L205` |
| Trivial twist | `grh/src/New/Determinant/Twist/FitTwists.lean#L59-L72` |
| Target lattice | `grh/src/New/Reduction/IntegralTargetForms.lean#L61-L116` |
| Index allowance | `grh/src/New/Reduction/Lattices/TwistedLattice.lean#L151-L167` |
| Determinant height | `grh/src/New/Reduction/Lattices/TwistedLattice.lean#L444-L463` |
| Product formula and lower bound | `grh/src/New/Reduction/Lattices/Heights.lean#L189-L230` |
| A, short generators | `grh/src/New/Reduction/ShortAndEnough.lean#L254-L263` |
| A, one translate | `grh/src/New/Reduction/ShortAndEnough.lean#L342-L369` |
| A, combined index | `grh/src/New/Reduction/ShortAndEnough.lean#L373-L381` |
| Projection estimate | `grh/src/New/Spanning/SecondMoment/FewTranslates.lean#L263-L326` |
| Second moment | `grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L251-L303` |
| Spread | `grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L332-L340` |
| B, selection | `grh/src/New/Reduction/ShortAndEnough.lean#L410-L455` |
| C, completed lower bound | `grh/src/New/Determinant/Twist/LongForms.lean#L209-L248` |
| C, cost before rounding | `grh/src/New/Determinant/Twist/LongForms.lean#L219-L248` |
| Final comparison | `grh/src/New/Reduction/MainInequality.lean#L130-L156` |
| Next use | `grh/src/New/Reduction/OneSidedBound.lean#L50-L60` |

| Compact input | Source |
| --- | --- |
| Scale inequalities | `grh-compact/src/New/Data/AdmissibleData.lean#L12-L34` |
| Rounded parameters | `grh-compact/src/New/Data/AdmissibleData.lean#L84-L151` |
| Height and remainder | `grh-compact/src/New/Endgame/ShortAndEnough.lean#L29-L43` |
| Weighted remainder | `grh-compact/src/New/Endgame/ShortAndEnough.lean#L84-L109` |
| Period | `grh-compact/src/New/Data/Different.lean#L83-L87` |
| Family height | `grh-compact/src/New/Heights/Heights.lean#L17-L23` |
| Trivial twist | `grh-compact/src/New/Exchange/LValueRatio.lean#L34-L44` |
| Injectivity | `grh-compact/src/New/Exchange/ChainNorms.lean#L50-L55` |
| Pairing and conjugate bounds | `grh-compact/src/Lib/Adelic/CuspForms/LevelForms.lean#L175-L233` |
| Index allowance | `grh-compact/src/New/Endgame/ShortAndEnough.lean#L127-L133` |
| Determinant lemma | `grh-compact/src/New/Heights/OneDeterminant.lean#L124-L149` |
| Product formula and lower bound | `grh-compact/src/New/Heights/Heights.lean#L62-L77` |
| A and B | `grh-compact/src/New/Endgame/ShortAndEnough.lean#L130-L178` |
| Spread | `grh-compact/src/New/Filling/FillingTheorem.lean#L16-L40` |
| Selection potential | `grh-compact/src/New/Heights/OneDeterminant.lean#L94-L112` |
| Selected family | `grh-compact/src/New/Endgame/LongForms.lean#L75-L92` |
| C, cost before rounding | `grh-compact/src/New/Endgame/LongForms.lean#L19-L71` |
| C, completed lower bound | `grh-compact/src/New/Endgame/LongForms.lean#L60-L71` |
| Final comparison | `grh-compact/src/New/Main.lean#L121-L145` |
| Next use | `grh-compact/src/New/Main.lean#L147-L167` |
