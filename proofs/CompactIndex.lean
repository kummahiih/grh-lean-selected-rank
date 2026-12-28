import New.CompactFloor
import Lib.Adelic.CuspForms.ClassReps

open Matrix InnerProductSpace

/-- Turn integral recombinations before lifting into the complex matrices on
the selected span. The bound for each prime is uniform over its embeddings. -/
theorem compact_index_floor
    {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {y : Fin n → V} (u : V →ₗ[ℂ] H)
    (hu : Function.Injective u) (i : LinearIndependent ℂ y) {α δ : ℝ}
    (upper : ∀ σ : ℂ ≃+* ℂ, ‖σ (gram ℂ (u ∘ y)).det‖ ≤ Real.exp α)
    {e : ℕ → ℝ} (he : ∀ U : Finset ℕ, ∑ l ∈ U, e l ≤ δ)
    (L : ∀ {l} [Fact l.Prime], (j : PadicPlace l) → Submodule (embValRing (ι := j)) H)
    (w : ∀ (ι : PrimePadicIso) (j : ℂ →+* ℂ_[ι.1]),
      ∀ x ∈ L ⟨j.comp (starRingEnd ℂ)⟩, ∀ z ∈ L ⟨j⟩, ‖j ⟪x, z⟫_ℂ‖ ≤ 1)
    (carry : ∀ l [Fact l.Prime] (j : PadicPlace l), ∃ m : Matrix (Fin n) (Fin n) embValRing,
      Real.exp (-e l) ≤ ‖ιₚ m.det‖ ∧ ∀ a, u (∑ k, m a k • y k) ∈ L j) :
    0 ≤ α + 2 * δ := by
  refine compact_selected_floor u hu i upper he (fun _ j ↦ (L ⟨j⟩).carrier) w fun ι j ↦ ?_
  obtain ⟨m, hm, hy⟩ := carry ι.1.1 ⟨j⟩
  refine ⟨(algebraMap ..).mapMatrix m, ?_, ?_⟩
  · simpa [← RingHom.map_det, -RingHom.mapMatrix_apply] using! hm
  · simpa using! hy
