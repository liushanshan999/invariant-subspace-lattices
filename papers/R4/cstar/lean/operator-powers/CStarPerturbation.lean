import CStarLift
import CStarApprox

set_option autoImplicit false
noncomputable section
namespace Recut
open scoped CStarAlgebra
variable {D E : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]

/-- The ideal-perturbation formulation, with the prescribed representative x.
The correction is fixed before the tolerance for nilpotent approximation. -/
theorem kernel_perturbation (π : D →⋆ₙₐ[ℂ] E) (surj : Function.Surjective π)
    (x : D) (hr : spectralRadius ℂ (π x : E⁺¹) = 0) :
    ∃ y : D, π y = 0 ∧ spectralRadius ℂ ((x + y : D) : D⁺¹) = spectralRadius ℂ (π x : E⁺¹) ∧
      ‖x + y‖ = ‖π x‖ ∧ ∀ ε : ℝ, 0 < ε →
        ∃ n : D, (∃ k : ℕ, CStarRamp.positivePower n k = 0) ∧
          ‖x + y - n‖ < ε ∧ ‖π x - π n‖ < ε := by
  obtain ⟨a,ha,ra,na⟩ := quasinilpotent_lift π surj (π x) hr
  refine ⟨a-x,by rw [map_sub,ha,sub_self],?_⟩
  rw [add_sub_cancel,ra,hr]
  refine ⟨rfl,na,?_⟩
  intro ε he
  obtain ⟨n,hn,dist⟩ := CStarRamp.approximation a ε (ra.trans_lt (ENNReal.ofReal_pos.mpr he))
  refine ⟨n,hn,dist,?_⟩
  rw [← ha,← map_sub]
  exact (NonUnitalStarAlgHom.norm_apply_le π _).trans_lt dist

#print axioms kernel_perturbation
#check @kernel_perturbation
end Recut
