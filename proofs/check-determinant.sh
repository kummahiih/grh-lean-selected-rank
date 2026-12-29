#!/usr/bin/env bash
# Reduced imports, complete proofs of the height and determinant lemmas.
# No substitute assumptions. Extracted modules exist only in the temporary directory.
set -euo pipefail
proof=$(cd "$(dirname "$0")" && pwd)
cd "${1:?supply grh-compact/}"
rev=72fead102f663d5c7a407964a13dc0cf9d977207
test "$(git rev-parse HEAD)" = "$rev"
git diff --exit-code "$rev" -- src lake-manifest.json lakefile.toml lean-toolchain
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT
cd src
# Restore just the needed instance priorities and simp rules from Lib.General.LinearAlgebra.Base.
# Include every proof in Heights.lean plus the required algebraicity and extension arguments.
{
  cat <<'LEAN'
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Data.FinEnum
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.Valuation.ValuationSubring
noncomputable section
LEAN
  sed -n '65,70p' Lib/General/LinearAlgebra/Base.lean
  sed -n '14p' Lib/General/NumberTheory/QuadField.lean
  echo 'open Cardinal IsAlgClosed Module'
  sed -n '38,47p' Lib/General/LinearAlgebra/CommonEigenvectors.lean
  sed -n '16,18p' Lib/PadicHodge/PeriodRings/Ainf.lean
  echo 'variable {p : ℕ} [Fact p.Prime] in'
  sed -n '/^noncomputable abbrev complexToCp /p' Lib/ClassField/Places/UnramifiedCharacters.lean
  sed -n '17,24p' Lib/CM/Genus/QuadraticZeta.lean
  echo 'section'
  echo 'variable {A : Type} [CommRing A] in'
  sed -n '53p' Lib/General/LinearAlgebra/AdelicRingDefs.lean
  sed -n '8,11p' Lib/General/Algebra/GeneralisedIndex.lean
  echo end
  echo 'open NumberField'
  echo 'variable {E : Type*} [Field E] [NumberField E] in'
  sed -n '57p' Lib/Adelic/Adeles/AdeleTopology.lean
  echo 'attribute [simp] Finset.prod_mul_distrib Finset.sum_add_distrib'
  sed -n '13,$p' New/Heights/Heights.lean
  echo 'end'
} > "$root/ReplayHeights.lean"
{
  echo 'import ReplayHeights'
  echo 'noncomputable section'
  echo 'open Module InnerProductSpace Finset EuclideanSpace Complex Matrix WithLp Fintype Submodule OrthonormalBasis LinearMap Real NormedField'
  echo 'variable {Θ W S : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Module.Finite ℂ W]'
  sed -n '124,$p' New/Heights/OneDeterminant.lean
  echo 'end'
} > "$root/ReplayDeterminant.lean"
# The valuation ring used in the compact index is the one in ClassReps.lean.
{
  echo 'import ReplayDeterminant'
  sed -n '87,89p' Lib/General/Algebra/AdicRingHomExt.lean
  echo 'open NormedField in'
  echo 'variable {p : ℕ} [Fact p.Prime] [ι : PadicPlace p] in'
  sed -n '58p' Lib/Adelic/CuspForms/ClassReps.lean
} > "$root/ReplayPlace.lean"
# Determinant Cauchy–Schwarz, including the monotonicity and Ostrowski–Taussky proofs.
{
  cat <<'LEAN'
import ReplayHeights
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Field
import Mathlib.Tactic.Peel
attribute [local simp] Matrix.sub_mulVec Matrix.add_mulVec Matrix.mulVec_smul Matrix.smul_mulVec Matrix.mulVec_add sub_eq_zero
variable {A : Type} [Semiring A] in
LEAN
  sed -n '/^open Matrix in lemma star_mulVec_dotProduct/,+1p' Lib/General/LinearAlgebra/Base.lean
  echo 'open Finset Real Nat Prime Matrix Polynomial Fin Function Norms.L2Operator ComplexOrder Fintype'
  echo 'variable {n : Type} [Fintype n]'
  sed -n '/^lemma ostrowski_taussky/,$p' Lib/General/Analysis/OstrowskiTaussky.lean
  echo 'open CStarAlgebra Complex MatrixOrder PiLp'
  echo 'variable {ι : Type} [Fintype ι] {A P Q : Matrix ι ι ℂ}'
  sed -n '71,88p' Lib/General/LinearAlgebra/HaarUnique.lean
} > "$root/ReplayPSD.lean"
cd ..
# Only imports change in these two proof files.
sed '1s/^import New.Heights.OneDeterminant$/import ReplayDeterminant/' \
  "$proof/CompactFloor.lean" > "$root/ReplayFloor.lean"
sed '1s/^import New.CompactFloor$/import ReplayFloor/;2s/^import Lib.Adelic.CuspForms.ClassReps$/import ReplayPlace/' \
  "$proof/CompactIndex.lean" > "$root/ReplayIndex.lean"
cp "$proof"/{SelectedRank,Bounds,CompactBound,CompactBudget}.lean "$root/"
names=(exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl isAlgebraic_of_padic
       IsIntMatrix.det_mem log_product_formula HeightLe.nonneg one_determinant
       compact_selected_floor compact_index_floor ostrowski_taussky
       norm_det_le_norm_det_of_posSemidef norm_det_sq_le_of_posSemidef
       CompactSelection.gram_upper CompactSelection.compact_bound
       CompactSelection.prime_budget_nonneg CompactSelection.index_iff_prime_budget)
{
  echo 'import CompactBudget'
  printf '#print axioms %s\n' "${names[@]}"
} > "$root/Check.lean"
lake env bash -eu -c '
  root=$1
  export LEAN_PATH="$root:$LEAN_PATH"
  cd "$root"
  opts=(-R "$root" --tstack=400000 -DmaxHeartbeats=4000000 -DmaxSynthPendingDepth=3
        -DautoImplicit=false -DrelaxedAutoImplicit=false)
  mods=(ReplayHeights ReplayDeterminant ReplayPlace ReplayFloor ReplayIndex ReplayPSD SelectedRank Bounds CompactBound CompactBudget)
  for mod in "${mods[@]}"; do
    lean "${opts[@]}" -o "$mod.olean" "$mod.lean"
  done
  # One module per process keeps the kernel replay within the runner memory budget.
  for mod in "${mods[@]}"; do leanchecker -v "$mod"; done
  lean "${opts[@]}" Check.lean
' replay "$root" | python3 "$proof/../scripts/check-axioms.py" "${names[@]}"
