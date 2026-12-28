# Why the main height cancels

[Paper (9 pages)](selected-rank.pdf) · [LaTeX](selected-rank.tex) · [Bibliography](references.bib) · [Lean checks](../README.md#reproduce-the-short-checks)

*Cancelling the main height at the selected rank in the shortened Alpöge–Claude argument*

Pauli Rikula · Research draft, 28 December 2026

The goal is to bound an error in a weighted sum over primes. Call that error
$r$. Two estimates contain the same quantity $H$, called the **main
height**. We would like to subtract the estimates so that $H$ disappears.

The difficulty is that the two estimates count different things. One counts
the $M$ independent vectors we chose. The other counts all $D$ dimensions
of the target space. If we choose two vectors in a three-dimensional space,
the first estimate contains $2H$ and the second contains $3H$.

**The key step is to show that a corrected volume bound is nonnegative.**
Dividing a nonnegative number by two gives at least as much as dividing it
by three. That small observation lets us compare the estimates at the same
scale.

## Two vectors in three dimensions

Take the ordinary integer grid in three dimensions and choose

$$
y_1=(1/2,0,0),\qquad y_2=(1/2,1/3,0).
$$

Both vectors lie in the same coordinate plane. They form a parallelogram
with base $1/2$ and height $1/3$, so its area is $1/6$.

The **Gram matrix** is a table of dot products. Entry $(i,j)$ is the
dot product of vectors $i$ and $j$. For these two vectors its determinant
is the square of the area, $1/36$. The logarithm of this determinant is negative.

Now clear the denominators. The vectors $2y_1$ and $3(y_2-y_1)$ are the two
unit coordinate vectors in the plane. The change multiplies the area by
$6$, so it multiplies the Gram determinant by $6^2$. Taking logarithms gives

$$
\log(1/36)+2\log 6=0.
$$

This explains both the factor **two** and the role of the selected rank.
We squared the area, and we measured it entirely in the plane. We never
needed a third vector.

## What changes in the arithmetic setting?

The paper measures the selected vectors after mapping them into an inner
product space. For this calculation it uses the **trivial twist**, which
multiplies by the constant character $1$. This choice is allowed at every
prime. The map is injective on the span of the chosen vectors, so their
images remain independent and the Gram determinant is nonzero.

Write $V$ for an upper bound on the logarithm of the squared volume, and
$\delta$ for the allowed logarithmic cost of clearing denominators. Set
$W=V+2\delta$. In the grid example we could take $V=\log(1/36)$ and
$\delta=\log 6$.

In the paper, denominators are handled one prime at a time. Each inner
product has two inputs. The proof clears denominators in both, using one
embedding for the second input and its complex conjugate for the first.
Both use the same cost limit at that prime. Summed over the primes,
the two costs together are at most $2\delta$.

Section 3 uses the volume bound at every complex embedding to show that
the Gram determinant is algebraic and to bound all its conjugates. The
**product formula** says that the logarithms of the absolute values of a
nonzero algebraic number, with the usual weights, sum to zero over all
places. Here the complex estimates contribute at most $V$ after averaging,
and the prime estimates contribute at most $2\delta$. Hence
$0\le V+2\delta=W$.

## The cancellation in one line

Theorems A and B of the existing argument supply enough short vectors
and control the cost of clearing denominators. The logarithm of each
squared length is at most $H-r+E$, where $E$ is the error allowed per
vector. Hadamard’s inequality bounds the volume by the product of the
lengths. Taking logarithms turns that product into a sum, so we can take
$V=M(H-r+E)$ for the squared volume.

Theorem C supplies the lower bound $D(H-3E)\le W$. It still uses a
completion to a basis of the whole space. The new determinant calculation
uses only the selected vectors. Putting the bounds together gives

$$
H-3E\ \le\ \frac{W}{D}\ \le\ \frac{W}{M}\ \le\ H-r+E+\frac{2\delta}{M}.
$$

The middle step uses $0\lt M\le D$ and $W\ge0$. If $W$ were negative,
the inequality would go the other way when $M\lt D$. For example,
$-6/3=-2$ is greater than $-6/2=-3$.

Subtract $H$ from both ends and rearrange. The result is

$$
r\le 4E+\frac{2\delta}{M}.
$$

We never needed to know the size or sign of $H$. Section 4 inserts the
existing rank and index estimates. They give $124E$ in the readable Lean
edition and $64E$ in the compact edition. The target is $E\log b$,
where $b$ is a scale parameter with $\log b\ge128$. Both constants
are smaller than $128$, so either estimate suffices.

## What the optional improvements do

- **Completion cost.** If the lower bound allows a cost $K$ for each of the
  $D-M$ missing directions, divide that cost by $D$ in the first step of
  the comparison. The extra term is $(D-M)K/D$. Section 5 shows this is
  sharp under the stated inequalities.
- **Selection.** Sections 6–7 keep track of the cost left unused when
  selection stops. Under the stronger selection hypotheses,
  $\delta\le6ME$. Substitution gives $r\le4E+12E=16E$.

The paper simplifies one part of the shortened Alpöge–Claude argument.
It relies on Theorem C and other arithmetic results and gives no independent
proof of the Riemann hypothesis.

## From the paper to Lean

| Question | Where to look |
| --- | --- |
| Why does the corrected bound have the right sign? | [Readable proof on the selected span](../proofs/SpanFloor.lean) and [compact determinant proof](../proofs/CompactFloor.lean) |
| How does the main height cancel? | [SelectedRank.lean](../proofs/SelectedRank.lean), especially `completion` at $K=0$ |
| How do the two editions reach the target? | [ReadableBound.lean](../proofs/ReadableBound.lean), [CompactBound.lean](../proofs/CompactBound.lean) and [Bounds.lean](../proofs/Bounds.lean) |
| Can the completion cost be improved from these inputs alone? | [Sharpness.lean](../proofs/Sharpness.lean) |
| Which assumptions remain? | [Verification scope](../README.md#what-the-proof-checks-cover) and [full upstream checks](../README.md#full-upstream-checks) |

The PDF records the checks available when the draft was written. Later
checks in this repository replay more of the determinant proofs with
reduced imports. The [51 axiom reports](../results/lean.txt) describe the
named declarations. The arithmetic assumptions are visible in their
statements. Full builds test whether the replacements work in the complete
upstream projects.

## Reproduce the examples and the PDF

Run the following from the repository root. The [calculation script](verify.py)
uses only the Python standard library. It checks the plane example and
finite sets of scalar and selection cases. The general proofs are in the paper.

```bash
cd paper
python3 -I -S -B verify.py | diff -u expected-output.txt -
```

A successful comparison prints nothing. To rebuild the PDF in a separate
directory, run these commands from the same `paper` directory with pdfLaTeX
installed. The source includes the typeset references.

```bash
out=$(mktemp -d)
pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$out" selected-rank.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$out" selected-rank.tex
echo "$out/selected-rank.pdf"
```

The PDF, source, bibliography, calculation script and [expected output](expected-output.txt)
are unchanged copies from [the merged manuscript at 446d8da](https://github.com/kummahiih/python-lattice-filtration-equations/tree/446d8da62b1da19e95791797f989084d37c8a7a1/paper/selected-rank).
The [original review notes](https://github.com/kummahiih/python-lattice-filtration-equations/blob/446d8da62b1da19e95791797f989084d37c8a7a1/paper/selected-rank/review.md)
describe the AI-assisted preparation and review of this draft. See the
[source license](../licenses/paper-MIT.txt).
