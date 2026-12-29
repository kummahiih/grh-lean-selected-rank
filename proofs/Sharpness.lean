import SelectedRank

/-! The converse to the weighted comparison, and the obstruction without
the determinant bound. These are statements about real inequalities only. -/

namespace SelectedRank

/-- Theorem 1. With zero completion cost the height cancels at the
selected rank, without a sign assumption on the height. -/
theorem selected_rank {M D H A E V r δ : ℝ} (pos : 0 < M) (rank : M ≤ D)
    (short : V ≤ M * (H - r + E)) (long : D * (H - A) ≤ V + 2 * δ)
    (gram : 0 ≤ V + 2 * δ) :
    r ≤ E + A + 2 * δ / M := by
  have zeroCost : D * (H - A) ≤ V + 2 * δ + (D - M) * 0 := by simpa using long
  simpa using completion pos rank short zeroCost gram

/-- Each contribution to the error beyond the actual remainder is visible.
The final term disappears at full rank. -/
theorem slack {M D : ℝ} (pos : 0 < M) (rank : M ≤ D) (A E δ K V H r : ℝ) :
    E + A + 2 * δ / M + (D - M) * K / D - r =
      (M * (H - r + E) - V) / M +
      (V + 2 * δ + (D - M) * K - D * (H - A)) / D +
      (D - M) * (V + 2 * δ) / (M * D) := by
  have dim := pos.trans_le rank
  field_simp
  ring

/-- The budget test is exact for every signed completion cost. In the converse,
take the corrected Gram bound to be zero and saturate the other inequalities. -/
theorem budget_iff {M D : ℝ} (pos : 0 < M) (rank : M ≤ D) (A E δ K L : ℝ) :
    (∀ H r V : ℝ, V ≤ M * (H - r + E) →
      D * (H - A) ≤ V + 2 * δ + (D - M) * K → 0 ≤ V + 2 * δ → r ≤ E + A + L) ↔
    2 * D * δ + M * (D - M) * K ≤ M * D * L := by
  have dim := pos.trans_le rank
  have equiv : E + A + 2 * δ / M + (D - M) * K / D ≤ E + A + L ↔
      2 * D * δ + M * (D - M) * K ≤ M * D * L := by
    field_simp
    constructor <;> intro h <;> linarith only [h]
  rw [← equiv]
  constructor
  · intro h
    apply h (A + (D - M) * K / D) _ (-(2 * δ))
    · apply le_of_eq
      field_simp
      ring
    · apply le_of_eq
      field_simp
      ring
    · exact (neg_add_cancel _).ge
  · intro h H r V short long gram
    exact (completion pos rank short long gram).trans h

/-- If the rank is strictly smaller, any proposed upper bound can be
violated with zero errors, index and completion cost if the floor is omitted. -/
theorem unbounded_without_floor {M D : ℝ} (pos : 0 < M) (lt : M < D) (b : ℝ) :
    ∃ H r V : ℝ, V = M * (H - r) ∧ D * H = V ∧ V < 0 ∧ b < r := by
  have dim := pos.trans lt
  have gap := sub_pos.mpr lt
  let r := max b 0 + 1
  have hr : 0 < r := by unfold r; linarith [le_max_right b (0 : ℝ)]
  let H := -(M * r) / (D - M)
  have hn : H < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos pos hr)) gap
  refine ⟨H, r, D * H, ?_, rfl, mul_neg_of_pos_of_neg dim hn, ?_⟩
  · unfold H
    field_simp
    ring
  · unfold r
    linarith [le_max_left b (0 : ℝ)]

end SelectedRank
