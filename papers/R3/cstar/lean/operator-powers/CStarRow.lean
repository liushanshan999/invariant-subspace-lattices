import CStarRamp
import Mathlib.Analysis.CStarAlgebra.Module.Constructions

set_option autoImplicit false
noncomputable section
namespace CStarRamp
open WithCStarModule Finset
open scoped InnerProductSpace
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem row_bound {ι : Type*} [Fintype ι] (L R : ι → A) (S : A) :
    ‖∑ i, L i * S * R i‖ ≤
      Real.sqrt ‖∑ i, L i * star (L i)‖ * ‖S‖ * Real.sqrt ‖∑ i, star (R i) * R i‖ := by
  let x := (equiv A (ι → A)).symm (fun i => star (R i))
  let y := (equiv A (ι → A)).symm (fun i => L i * S)
  have h := CStarModule.norm_inner_le (A := A) (C⋆ᵐᵒᵈ(A, ι → A)) (x := x) (y := y)
  rw [pi_inner, pi_norm, pi_norm] at h
  simp only [x, y, equiv_symm_pi_apply, inner_def, star_star] at h
  apply h.trans
  rw [mul_comm (Real.sqrt ‖∑ i, star (R i) * R i‖)]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hle : ∑ i, L i * S * star (L i * S) ≤
      ‖S * star S‖ • ∑ i, L i * star (L i) := by
    rw [smul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [star_mul, ← mul_assoc, mul_assoc (L i) S]
    exact CStarAlgebra.conjugate_le_norm_smul' (IsSelfAdjoint.mul_star_self _)
  have hb := CStarAlgebra.norm_le_norm_of_nonneg_of_le
    (sum_nonneg fun i _ => mul_star_self_nonneg (L i * S)) hle
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), CStarRing.norm_self_mul_star] at hb
  apply (Real.sqrt_le_sqrt hb).trans
  rw [Real.sqrt_mul (mul_nonneg (norm_nonneg S) (norm_nonneg S)),
    Real.sqrt_mul_self (norm_nonneg S), mul_comm]

#print axioms row_bound
end CStarRamp
