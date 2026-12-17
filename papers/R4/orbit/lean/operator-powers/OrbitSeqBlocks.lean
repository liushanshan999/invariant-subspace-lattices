import OrbitSeqFinite

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open Finset
open scoped ENNReal
variable (p : Scale) {X Y : Type} [Fintype X] [Fintype Y] (v : X → ℂ) (w : Y → ℂ)

theorem blocks_pow (hp : p.val ≠ ∞) :
    size p (Sum.elim v w) ^ p.val.toReal =
      size p v ^ p.val.toReal + size p w ^ p.val.toReal := by
  rw [size_pow p hp,size_pow p hp,size_pow p hp,Fintype.sum_sum_type]
  rfl

theorem blocks_sup :
    size supScale (Sum.elim v w) = max (size supScale v) (size supScale w) := by
  rw [size_sup,size_sup,size_sup]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr
    rintro (x|y)
    · exact le_max_of_le_left (norm_le_pi_norm v x)
    exact le_max_of_le_right (norm_le_pi_norm w y)
  apply max_le
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x =>
      norm_le_pi_norm (Sum.elim v w) (.inl x)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun y =>
    norm_le_pi_norm (Sum.elim v w) (.inr y)

theorem block_disjoint {ι : Type} (s : Finset ι) (v : ι → X → ℂ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, v i x = 0 ∨ v j x = 0)
    (hp : p.val ≠ ∞) :
    size p (∑ i ∈ s, v i) ^ p.val.toReal = ∑ i ∈ s, size p (v i) ^ p.val.toReal := by
  classical
  have hr := zero_lt_one.trans_le (real_one_le p hp)
  simp only [size_pow p hp,Finset.sum_apply]
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro x _
  by_cases hx : ∃ i ∈ s, v i x ≠ 0
  · obtain ⟨i,hi,ne⟩ := hx
    have hz (j) (hj : j ∈ s) (hji : j ≠ i) : v j x = 0 :=
      (h j hj i hi hji x).resolve_right ne
    rw [sum_eq_single_of_mem i hi hz,sum_eq_single_of_mem i hi]
    intro j hj hji
    rw [hz j hj hji,norm_zero,Real.zero_rpow hr.ne']
  push_neg at hx
  rw [sum_eq_zero hx,norm_zero,Real.zero_rpow hr.ne',sum_eq_zero]
  intro i hi
  rw [hx i hi,norm_zero,Real.zero_rpow hr.ne']

#print axioms blocks_pow
#print axioms blocks_sup
#print axioms block_disjoint
end OrbitSeq
