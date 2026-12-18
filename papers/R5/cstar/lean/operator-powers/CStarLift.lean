import CStarWalk

set_option autoImplicit false
noncomputable section
namespace Recut
open scoped CStarAlgebra
variable {D E : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]

/-- Every quasinilpotent element of a complex C*-quotient has a
quasinilpotent lift with the same norm, without units or separability. -/
theorem quasinilpotent_lift (π : D →⋆ₙₐ[ℂ] E) (surj : Function.Surjective π)
    (b : E) (hr : spectralRadius ℂ (b : E⁺¹) = 0) :
    ∃ a : D, π a = b ∧ spectralRadius ℂ (a : D⁺¹) = 0 ∧ ‖a‖ = ‖b‖ :=
  quotient_of_finite π b hr
    (ordinary (Unitization.starMap π) (Unitization.starMap_surjective surj) b)

#print axioms quasinilpotent_lift
#check @quasinilpotent_lift
end Recut
