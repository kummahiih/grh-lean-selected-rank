import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The flat row equation and its use in the weighted sum over a coset.
The numerical prime weights can be arbitrary real numbers in these identities. -/

namespace SelectedRank
open Finset

variable {α : Type*} [DecidableEq α]

/-- The only row with no outside, repeated or missing labels is the difference. -/
theorem sieve_equation (A B X : Finset α) :
    (X \ B) ∪ (X \ (X \ A)) ∪ (B \ (A ∪ X)) = ∅ ↔ X = B \ A := by
  simp only [union_eq_empty, sdiff_eq_empty_iff_subset]
  constructor
  · rintro ⟨⟨hB, hA⟩, hcover⟩
    ext t
    constructor
    · exact fun ht => mem_sdiff.mpr ⟨hB ht, (mem_sdiff.mp (hA ht)).2⟩
    · intro ht
      obtain ⟨hb, ha⟩ := mem_sdiff.mp ht
      exact (mem_union.mp (hcover hb)).resolve_left ha
  · rintro rfl
    refine ⟨⟨fun _ h => (mem_sdiff.mp h).1, fun _ h => ?_⟩, fun t ht => ?_⟩
    · exact mem_sdiff.mpr ⟨h, (mem_sdiff.mp h).2⟩
    · by_cases ha : t ∈ A
      · exact mem_union.mpr (.inl ha)
      · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨ht, ha⟩))

/-- Give each label in B the default price v and replace it by u on hits. -/
theorem sieve_sum (A B : Finset α) (u v : ℝ) :
    (∑ t ∈ B, if t ∈ A then u else v) = B.card * v + (B ∩ A).card * (u - v) := by
  calc
    _ = ∑ t ∈ B, (v + if t ∈ A then u - v else 0) := by
      refine sum_congr rfl fun t _ => ?_
      by_cases h : t ∈ A <;> simp [h]
    _ = _ := by
      rw [sum_add_distrib, sum_ite_mem B A (fun _ => u - v)]
      simp only [sum_const, nsmul_eq_mul]

variable {G H : Type*} [Group G] [Group H] [DecidableEq G] [DecidableEq H]
    (π : G →* H) (K A : Finset G) (c : H)
    (hK : ∀ t, t ∈ K ↔ π t = 1) (hA : ∀ t ∈ A, π t = c)

include hK hA

/-- A translate of the kernel meets either every designated site or none. -/
theorem sieve_coset_hits (g : G) :
    K.image (g * ·) ∩ A = if π g = c then A else ∅ := by
  ext t
  have hit : t ∈ K.image (g * ·) ↔ π g = π t := by
    rw [mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [map_mul, (hK y).mp hy, mul_one]
    · intro h
      refine ⟨g⁻¹ * t, (hK _).mpr ?_, mul_inv_cancel_left g t⟩
      rw [map_mul, map_inv, h, inv_mul_cancel]
  rw [mem_inter, hit]
  by_cases ht : t ∈ A
  · by_cases h : π g = c <;> simp [hA t ht, ht, h]
  · split <;> simp [ht]

/-- The coefficient of a single summand, with g the translating element. -/
theorem sieve_coset_sum (g : G) (u v : ℝ) :
    (∑ t ∈ K, if g * t ∈ A then u else v) =
      K.card * v + if π g = c then A.card * (u - v) else 0 := by
  have inj : Function.Injective (g * ·) := fun _ _ h => mul_left_cancel h
  have e := sieve_sum A (K.image (g * ·)) u v
  rw [sum_image inj.injOn, card_image_of_injective K inj,
      sieve_coset_hits π K A c hK hA g] at e
  by_cases h : π g = c <;> simpa [h] using e

/-- Sum the individual corrections over the indices whose translate hits A. -/
theorem sieve_weighted_sum {ι : Type*} (I : Finset ι) (g : ι → G) (w u v : ι → ℝ) :
    (∑ t ∈ K, ∑ i ∈ I, w i * (if g i * t ∈ A then u i else v i)) =
      K.card * (∑ i ∈ I, w i * v i) +
      A.card * (∑ i ∈ I with π (g i) = c, w i * (u i - v i)) := by
  rw [sum_comm, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, sieve_coset_sum π K A c hK hA (g i)]
  split <;> ring

end SelectedRank
