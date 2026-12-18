import CStarIdealPath

set_option autoImplicit false
noncomputable section
namespace CStarRamp
open Set
open scoped CStarAlgebra

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- An element mapping into the original ideal in the target unitization
must itself lie in the original ideal. -/
theorem lift_inr (π : A →⋆ₙₐ[ℂ] B) {z : A⁺¹} {b : B}
    (hz : Unitization.starMap π z = (b : B⁺¹)) :
    ∃ a : A, (a : A⁺¹) = z ∧ π a = b := by
  have h : z.fst = 0 := by
    simpa using congrArg (fun x : B⁺¹ => x.fst) hz
  have e : (z.snd : A⁺¹) = z := Unitization.ext h.symm rfl
  refine ⟨z.snd, e, Unitization.inr_injective (R := ℂ) ?_⟩
  rw [← Unitization.starMap_inr, e, hz]

/-- A reduction for *arbitrary* quotients. The only missing steps are
stated for surjective unital star homomorphisms, not for arbitrary
contractive algebra maps. -/
theorem quotient_reduction
    (fixed : ∀ φ : A⁺¹ →⋆ₐ[ℂ] B⁺¹, Function.Surjective φ → CStarPath.FixedLift φ)
    (endpoints : ∀ φ : A⁺¹ →⋆ₐ[ℂ] B⁺¹, Function.Surjective φ →
      ∀ p : ℝ → B⁺¹, ContinuousOn p (Icc 0 1) → CStarPath.LocalOrders p →
        CStarPath.Endpoint φ p)
    (π : A →⋆ₙₐ[ℂ] B) (surj : Function.Surjective π)
    (b : B) (hr : spectralRadius ℂ (b : B⁺¹) = 0) (K : ℕ) :
    ∃ a : A, π a = b ∧ spectralRadius ℂ (a : A⁺¹) = 0 ∧ ‖a‖ = ‖b‖ ∧
      ∀ n : ℕ, n < K → ‖positivePower a n‖ = ‖positivePower b n‖ := by
  let φ := Unitization.starMap π
  have onto : Function.Surjective φ := Unitization.starMap_surjective surj
  obtain ⟨z, hz, rz, powers⟩ := lift_from_endpoints φ.toAlgHom
    (NonUnitalStarAlgHom.norm_apply_le φ) (fixed φ onto) (endpoints φ onto) _ hr (K+1)
  obtain ⟨a, ha, hπ⟩ := lift_inr π (z := z) (b := b) hz
  subst z
  refine ⟨a, hπ, rz, ?_, fun n hn => ?_⟩
  · simpa only [pow_one, Unitization.norm_inr] using powers 1 Nat.one_pos (Nat.succ_pos K)
  · rw [power_norm, power_norm]
    exact powers _ (Nat.succ_pos n) (Nat.succ_le_succ hn.le)

#print axioms lift_inr
#print axioms quotient_reduction
#check @quotient_reduction
end CStarRamp
