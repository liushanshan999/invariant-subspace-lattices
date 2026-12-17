import CStarRecutLimit
import CStarQuotient

set_option autoImplicit false
noncomputable section
namespace Recut
open Set
open scoped CStarAlgebra
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] [Nontrivial A] [Nontrivial B]

omit [Nontrivial B] in
theorem radial_bound (b : B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    ‖(t • b) ^ k‖ ≤ ‖b ^ k‖ := by
  rw [smul_pow, norm_smul, Real.norm_of_nonneg (pow_nonneg ht.1 _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)

theorem radial_radius (b : B) (hr : spectralRadius ℂ b = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : spectralRadius ℂ (t • b) = 0 := by
  apply CStarPath.controlled_quasinilpotent (p := fun _ : ℝ => b)
    (s := Icc 0 1) isCompact_Icc continuousOn_const (fun _ _ => hr)
  exact fun k _ _ h => (radial_bound b ht k).trans (h 0 (left_mem_Icc.mpr zero_le_one))

def radial (π : A →⋆ₐ[ℂ] B) (b : B) (hr : spectralRadius ℂ b = 0) : Stage π b where
  x := 0
  q t := t • b
  start := by simp
  finish := one_smul _ _
  cx := spectrum.spectralRadius_zero
  cq := continuousOn_id.smul continuousOn_const
  rq _ ht := radial_radius b hr ht

/-- The preliminary step works at every target norm and keeps any
finite family of bounds strict at the target. -/
theorem from_advance (π : A →⋆ₐ[ℂ] B) (b : B) (hr : spectralRadius ℂ b = 0)
    (adv : Advance π b) (F : Finset (ℕ × ℝ))
    (hf : ∀ v ∈ F, 0 < v.1 ∧ ‖b ^ v.1‖ < v.2) :
    ∃ a : A, π a = b ∧ spectralRadius ℂ a = 0 ∧ ∀ v ∈ F, ‖a ^ v.1‖ ≤ v.2 := by
  let u := radial π b hr
  have close : u.close (‖b‖ + ‖b‖) := by
    intro t ht
    rw [dist_eq_norm]
    apply (norm_sub_le _ _).trans
    exact add_le_add_right (by simpa only [pow_one] using radial_bound b ht 1) _
  have ok (v : ℕ × ℝ) (hv : v ∈ F) : u.bound v := by
    obtain ⟨hk,h⟩ := hf v hv
    refine ⟨hk, ?_, fun t ht => (radial_bound b ht v.1).trans_lt h⟩
    change ‖(0 : A) ^ v.1‖ < v.2
    rw [zero_pow hk.ne', norm_zero]
    exact (norm_nonneg _).trans_lt h
  obtain ⟨w,hw,_,keep⟩ := adv u _ close _ (scale_pos 0) F ok
  exact limit (π := π) (by fun_prop) adv ⟨w,F,keep⟩ hw

variable {D E : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]

theorem quotient_of_advance (π : D →⋆ₙₐ[ℂ] E) (b : E)
    (hr : spectralRadius ℂ (b : E⁺¹) = 0)
    (adv : Advance (Unitization.starMap π) (b : E⁺¹)) :
    ∃ a : D, π a = b ∧ spectralRadius ℂ (a : D⁺¹) = 0 := by
  obtain ⟨z,hz,rz,_⟩ := from_advance (Unitization.starMap π) b hr adv ∅ (by simp)
  obtain ⟨a,ha,hπ⟩ := CStarRamp.lift_inr π (z := z) (b := b) hz
  exact ⟨a,hπ,by rwa [ha]⟩

#print axioms radial_bound
#print axioms radial_radius
#print axioms from_advance
#print axioms quotient_of_advance
#check @quotient_of_advance
end Recut
