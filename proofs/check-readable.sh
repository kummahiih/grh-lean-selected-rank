#!/usr/bin/env bash
# Replay all declarations of Heights, GramDeterminant and TwistedLattice.
# Only their imports are replaced. Extract the additional prerequisites from
# the pinned sources. Keep all generated modules outside the upstream checkout.
set -euo pipefail
proof=$(cd "$(dirname "$0")" && pwd)
cd "${1:?supply the path to grh-lean/grh}"
rev=72fead102f663d5c7a407964a13dc0cf9d977207
test "$(git rev-parse HEAD)" = "$rev"
git diff --exit-code "$rev" -- src lake-manifest.json lakefile.toml lean-toolchain
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT
mkdir -p "$root/New/Reduction/Lattices" "$root/New/Spanning/SecondMoment" "$root/Replay"
cp "$proof"/{RelativeIndex,Untwisted,SpanFloor,SelectedRank,Bounds,ReadableBound}.lean "$root/"

# Height calculus, the rational product formula and the embedding lemmas.
# Restore the instance/simp environment once supplied by the larger import tree.
{
  cat <<'LEAN'
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Data.FinEnum
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.Algebraize
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Field
import Mathlib.Tactic.Rify
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Data.Finsupp.Encodable
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open Padic PadicAlgCl Module
namespace New
LEAN
  sed -n '63,90p;125,128p' src/Lib/General/Algebra/AdicCompletion.lean
  echo 'end New'
  echo 'namespace New'
  echo 'variable {p : ℕ} [Fact p.Prime] in'
  sed -n '431,432p' src/Lib/ClassField/Places/ValuationSubrings.lean
  sed -n '48p' src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean
  echo 'end New'
  sed -n '55,99p' src/Lib/General/Geometry/GaloisCovers.lean
  echo 'open Cardinal in'
  sed -n '52,59p' src/Lib/PadicHodge/PeriodRings/Ainf.lean
  sed -n '46,64p' src/Lib/General/NumberTheory/PadicLimitsValuation.lean
  echo 'open NumberField'
  echo 'variable {E : Type*} [Field E] [NumberField E] in'
  sed -n '588p' src/Lib/Adelic/Adeles/Basic.lean
  echo 'attribute [simp] Finset.prod_mul_distrib Finset.sum_add_distrib Finset.sum_sub_distrib'
  sed '/^import /d' src/New/Reduction/Lattices/Heights.lean
  echo 'end'
} > "$root/Replay/Heights.lean"

# Determinant inequalities and the local valuation argument.
{
  echo 'import Replay.Heights'
  echo 'noncomputable section'
  echo 'set_option synthInstance.maxHeartbeats 200000'
  sed -n '33,37p;56,94p' src/Lib/General/Analysis/GaussianIntegral.lean
  sed -n '31,69p' src/Lib/General/LinearAlgebra/HermitianMatrices.lean
  echo 'end PosSemidefDet'
  sed -n '238,258p;274,294p' src/Lib/General/LinearAlgebra/MinorProducts.lean
  sed '/^import /d' src/Lib/General/LinearAlgebra/GramDeterminant.lean
  echo 'end'
} > "$root/Replay/Gram.lean"

# Actual TwistedLattice definitions, clearing matrices and conjugate bounds.
{
  echo 'import Replay.Gram'
  echo 'set_option synthInstance.maxHeartbeats 200000'
  sed -n '22,36p' src/New/Reduction/Lattices/Colength.lean
  echo 'end New'
  sed '/^import /d' src/New/Reduction/Lattices/TwistedLattice.lean
} > "$root/New/Reduction/Lattices/TwistedLattice.lean"
{
  echo 'import Mathlib.Analysis.Matrix.PosDef'
  sed -n '25,45p' src/New/Spanning/SecondMoment/FewTranslates.lean
  echo 'end New'
} > "$root/New/Spanning/SecondMoment/FewTranslates.lean"

names=(New.log_product_formula New.HeightLe.nonneg_of_one New.HeightLe.neg_le_of_norm_map_le
       New.norm_det_mul_det_gram_mul_det_le_one New.norm_det_pairing_sq_le
       New.TwistedLattice.CovolumeLe.norm_map_det_gram_le New.TwistedLattice.CovolumeLe.sumElim
       New.TwistedLattice.heightLe_pow_mul_det_gram New.PrimePadicIso.Carries.extend
       New.TwistedLattice.IndexLe.extend New.TwistedLattice.IndexLe.relative
       New.TwistedLattice.reserve_jump New.TwistedLattice.reserve_average
       New.TwistedLattice.select New.TwistedLattice.potential_step New.TwistedLattice.reserve_le
       New.TwistedLattice.select_of_spread New.TwistedLattice.select_images
       New.TwistedLattice.compare_at_rank New.TwistedLattice.log_price
       New.TwistedLattice.compare_images New.TwistedLattice.round_loss
       New.TwistedLattice.untwisted_floor New.TwistedLattice.untwisted_floor_on_span
       New.TwistedLattice.covolume_add_index_nonneg New.TwistedLattice.readable_bound
       New.TwistedLattice.relative_bound)
{
  echo "import ReadableBound"
  printf '#print axioms %s\n' "${names[@]}"
} > "$root/Check.lean"

lake env bash -eu -c '
  root=$1
  export LEAN_PATH="$root:$LEAN_PATH"
  opts=(-R "$root" --tstack=400000 -DmaxHeartbeats=4000000 -DmaxSynthPendingDepth=3
        -DautoImplicit=false -DrelaxedAutoImplicit=false)
  mods=(Replay.Heights Replay.Gram New.Reduction.Lattices.TwistedLattice
        New.Spanning.SecondMoment.FewTranslates RelativeIndex Untwisted SpanFloor
        SelectedRank Bounds ReadableBound)
  for mod in "${mods[@]}"; do
    file="$root/${mod//./\/}"
    lean "${opts[@]}" -o "$file.olean" "$file.lean"
  done
  leanchecker -v "${mods[@]}"
  lean "${opts[@]}" "$root/Check.lean"
' check-readable "$root" | python3 "$proof/../scripts/check-axioms.py" "${names[@]}"
