import New.Heights.OneDeterminant
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Have
import Mathlib.Tactic.Field
import Mathlib.Tactic.Rify
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Data.FinEnum

open Real

/-- Concavity bounds the unspent potential from below by the unused share of the initial one. -/
theorem SelectedRank.rank_price {D M d η c : ℝ} (hd : 0 ≤ D) (hm : 0 ≤ M) (hq : 0 ≤ d)
    (hη : 0 < η) (ranks : d + M = D)
    (budget : c + 5 * D * log (1 + d / D / η) ≤ 5 * D * log (1 + η⁻¹)) :
    c ≤ 5 * M * log (1 + η⁻¹) := by
  obtain rfl | hd := eq_or_lt_of_le hd
  · simp only [mul_zero, zero_mul, add_zero] at budget
    have mz : M = 0 := by linarith
    simpa [mz] using budget
  have weights : d / D + M / D = 1 := by rw [← add_div, ranks, div_self hd.ne']
  have conc := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1 + η⁻¹ ∈ Set.Ioi (0 : ℝ) from add_pos one_pos (inv_pos.mpr hη))
    (show (1 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.2 (by norm_num))
    (div_nonneg hq hd.le) (div_nonneg hm hd.le) weights
  have avg : d / D * (1 + η⁻¹) + M / D * 1 = 1 + d / D / η := by
    rw [mul_add, mul_one, mul_one, add_right_comm, weights, div_eq_mul_inv (d / D)]
  simp only [smul_eq_mul, log_one, mul_zero, add_zero, avg] at conc
  have low := mul_le_mul_of_nonneg_left conc hd.le
  rw [← mul_assoc, mul_div_cancel₀ _ hd.ne'] at low
  linarith only [budget, low, congrArg (· * log (1 + η⁻¹)) ranks]

/- Adapted from grh-compact/src/New/Heights/OneDeterminant.lean, lines 97–111.
Copyright 2026 Anthropic, PBC. Apache 2.0. Modified to retain the cost
of the unused rank and apply rank_price before dropping the reserve. -/
open Finset Module LinearMap Submodule
variable {Θ V W : Type} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [Module.Finite ℂ V] [Module.Finite ℂ W]

/-- At the original stopping rank, price the selected span rather than the ambient space. -/
lemma SelectedRank.exists_few_translates_by_rank {B : Θ → V →ₗ[ℂ] W} {η}
    (hη : 0 < η) (h : IsSpread B η) [Nontrivial V] :
    ∃ t, #t * finrank ℂ V ≤ 5 * finrank ℂ ↥(⨆ s ∈ t, (B s).range) * Real.log (1 + η⁻¹) ∧
    (1 - 4 * η) * finrank ℂ W ≤ finrank ℂ ↥(⨆ s ∈ t, (B s).range) := by
  let T (t : Finset Θ) := ⨆ s ∈ t, (B s).range
  let ψ (F : Submodule ℂ W) := 5 * finrank ℂ W * Real.log (1 + finrank ℂ (W ⧸ F) / finrank ℂ W / η)
  refine (exists_maximalFor_of_wellFoundedGT (fun t ↦ #t * finrank ℂ V + ψ (T t) ≤
    5 * finrank ℂ W * Real.log (1 + η⁻¹)) T ⟨∅, by
    simp [ψ]; grw [finrank_quotient_le, div_self_le_one]; simp⟩).imp fun t ⟨ht, m⟩ ↦
    (h (T t)).rec fun s _ ↦ ⟨SelectedRank.rank_price (D := finrank ℂ W)
      (d := finrank ℂ (W ⧸ T t)) (M := finrank ℂ (T t)) (by positivity)
      (by positivity) (by positivity) hη (by exact_mod_cast (T t).finrank_quotient_add_finrank) ht, ?_⟩
  by_contra
  obtain ⟨_ | _, m⟩ := em (finrank ℂ W = 0), @m (insert s t), (T t).finrank_quotient_add_finrank,
    ((T t).mkQ ∘ₗ B s).index_eq_of_finiteDimensional <;> simp_all [T, index, t.iSup_insert]
  grw [range_comp, ker_comp, ker_mkQ, card_insert_le] at *
  have : ψ (T t ⊔ (B s).range) - ψ (T t) ≤ -finrank ℂ V := by
    grw [← mul_sub, ← log_div, log_le_sub_one_of_pos] <;> try positivity
    rify [field, (quotientQuotientEquivQuotientSup ..).finrank_eq] at *; nlinarith
  simpa [T, m (by grind), finrank_pos.ne']
