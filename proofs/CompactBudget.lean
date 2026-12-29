import CompactBound

namespace CompactSelection
open Matrix Real

/-- At each prime a single integral clearing matrix forces a nonnegative charge. -/
theorem prime_budget_nonneg {l : ℕ} [Fact l.Prime] (j : PadicPlace l)
    {n : ℕ} (u : Matrix (Fin n) (Fin n) embValRing) {e : ℝ}
    (h : exp (-e) ≤ ‖ιₚ u.det‖) : 0 ≤ e := by
  have a : ‖ιₚ u.det‖ ≤ 1 := u.det.prop
  simpa only [Real.exp_le_one_iff, neg_nonpos] using h.trans a

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [One T]
    {Z : T → Type} [∀ t, NormedAddCommGroup (Z t)] [∀ t, InnerProductSpace ℂ (Z t)]
    {Θ : ∀ t, V →ₗ[ℂ] Z t} {levelNorm : T → ℕ}
    {L : ∀ (t : T) {l} [Fact l.Prime], (j : PadicPlace l) →
      Submodule (embValRing (ι := j)) (Z t)} {n : ℕ}

/-- The compact index quantifiers give precisely a nonnegative prime allowance
when the trivial twist has modulus norm one. -/
theorem index_iff_prime_budget {y : Fin n → V} {δ : ℝ} (one : levelNorm 1 = 1) :
    IndexLe Θ levelNorm L y δ ↔
    ∃ e : ℕ → ℝ, (∀ l : ℕ, l.Prime → 0 ≤ e l) ∧
      (∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, e l ≤ δ) ∧
      ∀ l [Fact l.Prime] (j : PadicPlace l) (t : T), l.Coprime (levelNorm t) →
        ∃ m : Matrix (Fin n) (Fin n) embValRing, exp (-e l) ≤ ‖ιₚ m.det‖ ∧
          ∀ a, Θ t (∑ k, m a k • y k) ∈ L t j := by
  constructor
  · rintro ⟨e, he, carry⟩
    refine ⟨e, ?_, fun U _ ↦ he U, carry⟩
    intro l hl
    have : Fact l.Prime := ⟨hl⟩
    obtain ⟨σ, _⟩ := exists_ringEquiv_extend (mk_complex_eq_mk_padicAlgCl (p := l))
      (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl l))
    let j : PadicPlace l := ⟨complexToCp σ⟩
    obtain ⟨m, hm, _⟩ := carry l j 1 (by simp [one])
    exact prime_budget_nonneg j m hm
  · rintro ⟨e, _, he, carry⟩
    refine ⟨fun l ↦ if l.Prime then e l else 0, ?_, ?_⟩
    · intro U
      rw [← Finset.sum_filter]
      exact he _ (fun l h ↦ (Finset.mem_filter.mp h).2)
    · intro l hl j t ht
      simpa only [ite_eq_left hl.out] using carry l j t ht

end CompactSelection
