import SelectedRank

/-! Constants of the paper. These results start from the displayed inequalities,
without an additional sign or absolute-value hypothesis on the main height. -/

namespace SelectedRank
open Real

/-- With the two original rank and index estimates, c = λ = 2 gives 124E
and c = λ = 1 gives 64E. Here E = log b · E₀ and E₀ = fa(log b)³. -/
theorem original_bounds {M D H V E₀ δ r b c lam : ℝ}
    (dim : 0 < D) (rank : M ≤ D) (hb : 0 < b) (scale : 128 ≤ log b)
    (base : 0 ≤ E₀) (edition : (c = 2 ∧ lam = 2) ∨ (c = 1 ∧ lam = 1))
    (many : (1 - 4 / b ^ 2) * D ≤ M)
    (index : δ ≤ 5 * c * D * log (1 + lam * b ^ 2) * E₀)
    (short : V ≤ M * (H - r + log b * E₀))
    (long : D * (H - 3 * (log b * E₀)) ≤ V + 2 * δ)
    (gram : 0 ≤ V + 2 * δ) :
    r ≤ (4 + 60 * c) * (log b * E₀) ∧ r ≤ log b ^ 2 * E₀ := by
  have hc : 0 ≤ c ∧ c ≤ 2 ∧ 0 < lam ∧ lam ≤ 2 := by
    rcases edition with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hB : 0 ≤ log b := by linarith
  have h3 : 3 ≤ b := by linarith [log_le_sub_one_of_pos hb]
  have hsq : 9 ≤ b ^ 2 := by nlinarith
  have share : 4 / b ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have half : D ≤ 2 * M := by
    linarith only [many, mul_le_mul_of_nonneg_right share dim.le]
  have pos : 0 < M := by linarith
  have small : log (1 + lam * b ^ 2) ≤ 3 * log b := by
    have hl := hc.2.2.1
    have h : 1 + lam * b ^ 2 ≤ b ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right hc.2.2.2 (sq_nonneg b),
        mul_nonneg (sub_nonneg.mpr h3) (sq_nonneg b)]
    simpa [log_pow] using log_le_log (by positivity) h
  have cost : δ ≤ 5 * c * (2 * M) * (3 * log b) * E₀ := by
    have h := hc.1
    apply index.trans
    gcongr
    exact Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hc.2.2.1.le (sq_nonneg _)))
  have rate : 2 * δ / M ≤ 60 * c * (log b * E₀) := by
    rw [div_le_iff₀ pos]
    linarith only [cost]
  have cmp := completion (K := 0) pos rank short (by simpa using long :
      D * (H - 3 * (log b * E₀)) ≤ V + 2 * δ + (D - M) * 0) gram
  have result : r ≤ (4 + 60 * c) * (log b * E₀) := by
    simp only [mul_zero, zero_div, add_zero] at cmp
    linarith only [cmp, rate]
  refine ⟨result, result.trans ?_⟩
  rw [sq, mul_assoc (log b)]
  exact mul_le_mul_of_nonneg_right (by linarith [hc.2.1]) (by positivity)

/-- The last scalar step of the earlier stopping argument. A supply of short
vectors with this index, and the unrounded lower bound, remain inputs. -/
theorem earlier_stop {M D H V E A δ r K b X : ℝ}
    (pos : 0 < M) (rank : M ≤ D) (hb : 0 < b) (hx : 0 < X)
    (loss : A ≤ 2 * E) (scale : 4 * b ≤ E)
    (stop : D - M ≤ D / (b * X ^ 2)) (cost : K ≤ 3 * X ^ 2 * b ^ 2)
    (price : δ / M ≤ 21 / 10 * E)
    (short : V ≤ M * (H - r + E))
    (long : D * (H - A) ≤ V + 2 * δ + (D - M) * K)
    (gram : 0 ≤ V + 2 * δ) : r ≤ 8 * E := by
  have dim := pos.trans_le rank
  have payment : (D-M) * K / D ≤ 3 * b := by
    calc
      _ ≤ (D / (b * X ^ 2)) * (3 * X ^ 2 * b ^ 2) / D := by
        apply div_le_div_of_nonneg_right _ dim.le
        exact (mul_le_mul_of_nonneg_left cost (sub_nonneg.mpr rank)).trans
          (mul_le_mul_of_nonneg_right stop (by positivity))
      _ = _ := by field_simp
  have cmp := completion pos rank short long gram
  rw [mul_div_assoc] at cmp
  linarith

end SelectedRank
