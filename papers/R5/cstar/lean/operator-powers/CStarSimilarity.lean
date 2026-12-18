import CStarRepair

set_option autoImplicit false
noncomputable section
namespace Recut
open scoped CStarAlgebra
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
  [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

theorem square_unit (π : A →⋆ₐ[ℂ] B) (y : A) (hy : 1 ≤ y) (he : π y = 1) :
    ∃ u : Aˣ, π u = 1 ∧ star (u : A) * u = y := by
  have hp := zero_le_one.trans hy
  have h : IsUnit y := by
    rw [← spectrum.zero_notMem_iff ℝ]
    intro h0
    exact (not_le_of_gt (zero_lt_one : (0:ℝ) < 1))
      ((CFC.one_le_iff (R := ℝ) y (IsSelfAdjoint.of_nonneg hp)).mp hy 0 h0)
  obtain ⟨u,hu⟩ := (CFC.isUnit_sqrt_iff y hp).mpr h
  refine ⟨u,?_,?_⟩
  · have hπ : LipschitzWith 1 π := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      simpa only [NNReal.coe_one,one_mul,dist_eq_norm,map_sub] using
        NonUnitalStarAlgHom.norm_apply_le π (a-b)
    have hs : π (CFC.sqrt y) = CFC.sqrt (π y) := by
      rw [CFC.sqrt_eq_cfc,CFC.sqrt_eq_cfc]
      exact π.map_cfc _ _ (by fun_prop) hπ.continuous hp (map_nonneg π hp)
    rw [hu,hs,he,CFC.sqrt_one]
  · rw [hu,(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg y)).star_eq,CFC.sqrt_mul_sqrt_self y hp]

/-- Normalize any existing quasinilpotent lift. The similarity can be
chosen to be the identity in the quotient. -/
theorem normalize (π : A →⋆ₐ[ℂ] B) (a : A) (hr : spectralRadius ℂ a = 0)
    (hn : π a ≠ 0) :
    ∃ z : A, π z = π a ∧ spectralRadius ℂ z = 0 ∧ ‖z‖ = ‖π a‖ := by
  obtain ⟨y,hy,he,w⟩ := repair π a hr (norm_pos_iff.mpr hn) le_rfl
  obtain ⟨u,hu,hs⟩ := square_unit π y hy he
  have hi : π (↑u⁻¹ : A) = 1 := by
    simpa only [map_mul,hu,one_mul,map_one] using congrArg π (Units.mul_inv u)
  let z := (u : A) * a * ↑u⁻¹
  have hz : π z = π a := by simp only [z,map_mul,hu,hi,one_mul,mul_one]
  refine ⟨z,hz,?_,le_antisymm ?_ ?_⟩
  · unfold z spectralRadius
    rw [spectrum.units_conjugate]
    exact hr
  · exact CStarRamp.similar_bound (norm_nonneg _) w (d := 1)
      (by rwa [one_smul]) (Units.mul_inv u) zero_le_one
  · rw [← hz]
    exact NonUnitalStarAlgHom.norm_apply_le π z

variable {D E : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]

theorem norm_lift (π : D →⋆ₙₐ[ℂ] E) (b : E)
    (lift : ∃ a : D, π a = b ∧ spectralRadius ℂ (a : D⁺¹) = 0) :
    ∃ a : D, π a = b ∧ spectralRadius ℂ (a : D⁺¹) = 0 ∧ ‖a‖ = ‖b‖ := by
  by_cases h : b = 0
  · subst b
    exact ⟨0,map_zero _,by rw [Unitization.inr_zero,spectrum.spectralRadius_zero],by simp⟩
  obtain ⟨a,rfl,hr⟩ := lift
  have hn : Unitization.starMap π (a : D⁺¹) ≠ 0 := by
    rw [Unitization.starMap_inr, ← Unitization.inr_zero]
    exact (Unitization.inr_injective (R := ℂ)).ne h
  obtain ⟨z,hz,rz,eq⟩ := normalize (Unitization.starMap π) _ hr hn
  rw [Unitization.starMap_inr] at hz eq
  obtain ⟨x,hx,hπ⟩ := CStarRamp.lift_inr π (z := z) (b := π a) hz
  subst z
  exact ⟨x,hπ,rz,by simpa only [Unitization.norm_inr] using eq⟩

theorem norm_of_advance (π : D →⋆ₙₐ[ℂ] E) (b : E)
    (hr : spectralRadius ℂ (b : E⁺¹) = 0)
    (adv : Advance (Unitization.starMap π) (b : E⁺¹)) :
    ∃ a : D, π a = b ∧ spectralRadius ℂ (a : D⁺¹) = 0 ∧ ‖a‖ = ‖b‖ :=
  norm_lift π b (quotient_of_advance π b hr adv)

#print axioms square_unit
#print axioms normalize
#print axioms norm_lift
#print axioms norm_of_advance
#check @norm_lift
end Recut
