import SpanFloor
import Bounds

namespace New.TwistedLattice
open Module Real Submodule

/-- The selected-list interface to Theorem C, in the readable normalization.
The family, its length estimates, its carrier and the long inequality remain inputs. -/
theorem readable_bound {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [One T] {L : TwistedLattice V T} {n : ℕ} {y : Fin n → V}
    {H r f a b δ : ℝ} (hb : 0 < b) (scale : 128 ≤ log b) (base : 0 ≤ f * a)
    (dim : 0 < finrank ℂ V)
    (inj : Set.InjOn (L.lift 1) (span ℂ (Set.range y)))
    (allow : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime 1)
    (ind : LinearIndependent ℂ y) (many : (1 - 4 / b ^ 2) * finrank ℂ V ≤ n)
    (short : ∀ i σ, L.normSqAt (y i) σ ≤ exp (H - r + f * a * log b ^ 4))
    (index : L.IndexLe y δ)
    (price : δ ≤ 10 * finrank ℂ V * log (1 + 2 * b ^ 2) * (f * a * log b ^ 3))
    (long : ∀ {c d : ℝ}, LinearIndependent ℂ y → (1 - 4 / b ^ 2) * finrank ℂ V ≤ n →
      L.IndexLe y d → L.CovolumeLe y c →
      finrank ℂ V * (H - 3 * (f * a * log b ^ 4)) ≤ c + 2 * d) :
    r ≤ 124 * (f * a * log b ^ 4) ∧ r ≤ f * a * log b ^ 5 := by
  have rank : (n : ℝ) ≤ finrank ℂ V := by simpa using ind.fintype_card_le_finrank
  have cov := covolumeLe_of_normSqAt_le short
  have gram := untwisted_floor_on_span inj allow ind index cov
  have h := long ind many index cov
  have nonneg : 0 ≤ log b := by linarith
  have e : log b * (f * a * log b ^ 3) = f * a * log b ^ 4 := by ring
  have result := SelectedRank.original_bounds (c := 2) (lam := 2) (H := H) (r := r)
    (E₀ := f * a * log b ^ 3) (Nat.cast_pos.mpr dim) rank hb scale (by positivity)
    (Or.inl ⟨rfl, rfl⟩) many (by norm_num; exact price)
    (by rw [e]) (by rw [e]; exact h) gram
  rw [e, show log b ^ 2 * (f * a * log b ^ 3) = f * a * log b ^ 5 by ring] at result
  norm_num at result
  exact result

/-- Relative selection with a simultaneous witness for the index and remainder.
The input charge is for a whole source per translate. Shortness is assumed on
the offered images. The corrected Gram bound follows from the selected list. -/
theorem relative_bound {V T W S : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [One T]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [Nontrivial W] (L : TwistedLattice V T) (A : S → W →ₗ[ℂ] V)
    (R : Submodule ℂ W) (F : S → R →ₗ[ℂ] V) (short : Set R)
    {ε B C H E X : ℝ} (hB : 2 ≤ B) (hC : 0 ≤ C) (hE : E = C * B)
    (small : 4 * (exp B ^ 2)⁻¹ < 1) (dim : 0 < finrank ℂ V)
    (spread : IsSpread A ε)
    (large : (1 + ε - (exp B ^ 2)⁻¹) * (finrank ℂ W : ℝ) ≤ finrank ℂ R)
    (range_eq : ∀ s, (F s).range = R.map (A s)) (spans : span ℂ short = ⊤)
    (charge : ∀ s (k : ℕ) (y : Fin k → V), (∀ i, y i ∈ F s '' short) →
      L.IndexLe y (finrank ℂ W * C))
    (inj : Function.Injective (L.lift 1)) (allow : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime 1)
    (lengths : ∀ s v, v ∈ F s '' short → ∀ σ, L.normSqAt v σ ≤ exp (H-X+E))
    (long : ∀ {k : ℕ} {y : Fin k → V} {c δ : ℝ}, LinearIndependent ℂ y →
      (1 - 4 / exp B ^ 2) * finrank ℂ V ≤ k → L.IndexLe y δ → L.CovolumeLe y c →
      finrank ℂ V * (H - 3*E) ≤ c + 2*δ) :
    ∃ (k : ℕ) (y : Fin k → V) (δ : ℝ), LinearIndependent ℂ y ∧
      (∀ i, ∃ s, y i ∈ F s '' short) ∧ (1 - 4 / exp B ^ 2) * finrank ℂ V ≤ k ∧
      L.IndexLe y δ ∧ δ ≤ k * (6*E) ∧ X ≤ 16*E := by
  obtain ⟨k, y, δ, ind, mem, many, idx, price⟩ :=
    L.select_images A R (fun s ↦ F s '' short) hC (by positivity) small dim spread large
      (fun s ↦ by rw [span_image, spans, Submodule.map_top, range_eq])
      (fun s k y _ ↦ charge s k y)
  have threshold : (1 - 4 / exp B ^ 2) * finrank ℂ V ≤ k := by rwa [div_eq_mul_inv]
  have cov : L.CovolumeLe y (k * (H-X+E)) := by
    refine covolumeLe_of_normSqAt_le fun i ↦ ?_
    obtain ⟨s, hs⟩ := mem i
    exact lengths s _ hs
  have floor := untwisted_floor_on_span inj.injOn allow ind idx cov
  have lower := long ind threshold idx cov
  have hk : 0 < (k : ℝ) := lt_of_lt_of_le (mul_pos (sub_pos.mpr small) (Nat.cast_pos.mpr dim)) many
  have hd : k ≤ finrank ℂ V := by simpa using ind.fintype_card_le_finrank
  have rate : δ ≤ k * (6*E) := by
    rw [hE]
    linarith [mul_le_mul_of_nonneg_left (log_price hB hC small) (Nat.cast_nonneg (α := ℝ) k)]
  refine ⟨k, y, δ, ind, mem, threshold, idx, rate, ?_⟩
  have result := compare_at_rank (R := X) (E := E) hk hd floor lower (le_refl _) rate
  linarith

end New.TwistedLattice
