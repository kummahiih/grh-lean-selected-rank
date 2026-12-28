import ReplayIndex
import ReplayPSD
import Bounds

namespace CompactSelection
open Matrix Module Real InnerProductSpace

open ComplexOrder

/-- Write Q σ for the Gram matrix of the conjugated values. The upper right block
is the original Gram matrix mapped entrywise by σ, using conjugation on the
other copy. No commutation of σ and complex conjugation is assumed. -/
theorem gram_upper {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ} {c : ℝ}
    {Q : (ℂ ≃+* ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (psd : ∀ σ, (fromBlocks (Q ((starRingAut.trans σ).trans starRingAut))
      (G.map σ) (G.map σ)ᴴ (Q σ)).PosSemidef)
    (short : ∀ σ, ‖(Q σ).det‖ ≤ exp c) (σ : ℂ ≃+* ℂ) :
    ‖σ G.det‖ ≤ exp c := by
  rw [σ.map_det]
  apply le_of_sq_le_sq _ (exp_nonneg c)
  refine (norm_det_sq_le_of_posSemidef (psd σ)).trans ?_
  rw [sq]
  exact mul_le_mul (short _) (short _) (norm_nonneg _) (exp_nonneg _)

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {Z : T → Type} [∀ t, NormedAddCommGroup (Z t)] [∀ t, InnerProductSpace ℂ (Z t)]
    (Θ : ∀ t, V →ₗ[ℂ] Z t) (levelNorm : T → ℕ)
    (L : ∀ (t : T) {l} [Fact l.Prime], (j : PadicPlace l) →
      Submodule (embValRing (ι := j)) (Z t)) {n : ℕ}

/-- The quantifiers of compact Data.IndexLe with the spaces, levels, lifts and
integral submodules abstracted. The same e works for every embedding and twist. -/
def IndexLe (y : Fin n → V) (δ : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, (∀ U : Finset ℕ, ∑ l ∈ U, e l ≤ δ) ∧
  ∀ l [Fact l.Prime] (j : PadicPlace l) (t : T), l.Coprime (levelNorm t) →
    ∃ m : Matrix (Fin n) (Fin n) embValRing, exp (-e l) ≤ ‖ιₚ m.det‖ ∧
      ∀ a, Θ t (∑ k, m a k • y k) ∈ L t j

/-- The selected-list interface to Theorem C, in the compact normalization.
The family, integral pairing, mixed block positivity and Theorem C remain
inputs. The corrected lower bound is obtained here from the index at twist 1. -/
theorem compact_bound [One T] [FiniteDimensional ℂ V] {y : Fin n → V}
    {H r b budget δ : ℝ} (hb : 0 < b) (scale : 128 ≤ log b) (base : 0 ≤ budget)
    (dim : 0 < finrank ℂ V) (inj : Function.Injective (Θ 1)) (hOne : levelNorm 1 = 1)
    (ind : LinearIndependent ℂ y) (many : (1 - 4 / b ^ 2) * finrank ℂ V ≤ n)
    (Q : (ℂ ≃+* ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (short : ∀ σ, ‖(Q σ).det‖ ≤ exp (n * (H - r + log b * budget)))
    (psd : ∀ σ, (fromBlocks (Q ((starRingAut.trans σ).trans starRingAut))
      ((gram ℂ (Θ 1 ∘ y)).map σ) ((gram ℂ (Θ 1 ∘ y)).map σ)ᴴ (Q σ)).PosSemidef)
    (pairing : ∀ (ι : PrimePadicIso) (j : ℂ →+* ℂ_[ι.1]),
      ∀ x ∈ L 1 ⟨j.comp (starRingEnd ℂ)⟩, ∀ z ∈ L 1 ⟨j⟩, ‖j ⟪x, z⟫_ℂ‖ ≤ 1)
    (index : IndexLe Θ levelNorm L y δ)
    (price : δ ≤ 5 * finrank ℂ V * log (1 + b ^ 2) * budget)
    (long : ∀ {c d : ℝ}, LinearIndependent ℂ y → (1 - 4 / b ^ 2) * finrank ℂ V ≤ n →
      IndexLe Θ levelNorm L y d → (∀ σ, ‖(Q σ).det‖ ≤ exp c) →
      finrank ℂ V * (H - 3 * (log b * budget)) ≤ c + 2 * d) :
    r ≤ 64 * (log b * budget) ∧ r ≤ log b ^ 2 * budget := by
  have rank : (n : ℝ) ≤ finrank ℂ V := by simpa using ind.fintype_card_le_finrank
  have h := long ind many index short
  obtain ⟨e, he, carry⟩ := index
  have gram := compact_index_floor (Θ 1) inj ind (gram_upper psd short) he
    (fun {l} [Fact l.Prime] j ↦ L 1 j) pairing
    (fun l _ j ↦ carry l j 1 (by simp [hOne]))
  have result := SelectedRank.original_bounds (c := 1) (lam := 1) (H := H) (r := r)
    (E₀ := budget) (Nat.cast_pos.mpr dim) rank hb scale base (Or.inr ⟨rfl, rfl⟩)
    many (by simpa using price) le_rfl h gram
  norm_num at result
  exact result

end CompactSelection
