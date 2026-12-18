import CStarSeries

set_option autoImplicit false
noncomputable section
namespace Recut
open scoped CStarAlgebra
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
  [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

theorem defect_kernel (π : A →⋆ₐ[ℂ] B) (x : A) (hx : ‖π x‖ ≤ 1) :
    π ((star x * x - 1)⁺) = 0 := by
  have le : star (π x) * π x ≤ 1 := by
    rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _),
      CStarRing.norm_star_mul_self]
    exact mul_le_one₀ hx (norm_nonneg _) hx
  have sa : IsSelfAdjoint (star x * x - 1) :=
    (IsSelfAdjoint.of_nonneg (star_mul_self_nonneg x)).sub (IsSelfAdjoint.of_nonneg zero_le_one)
  have sb := sa.map π
  have hπ : LipschitzWith 1 π := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm,map_sub] using
      NonUnitalStarAlgHom.norm_apply_le π (a-b)
  have h : π ((star x * x - 1)⁺) = (π (star x * x - 1))⁺ := by
    rw [CFC.posPart_def,CFC.posPart_def,cfcₙ_eq_cfc (hf0 := by simp),
      cfcₙ_eq_cfc (hf0 := by simp)]
    exact π.map_cfc _ _ (by fun_prop) hπ.continuous sa sb
  rw [h,CFC.posPart_eq_zero_iff _ sb,map_sub,map_mul,map_star,map_one]
  exact sub_nonpos.mpr le

theorem repair (π : A →⋆ₐ[ℂ] B) (a : A) (hr : spectralRadius ℂ a = 0)
    {s : ℝ} (hs : 0 < s) (hb : ‖π a‖ ≤ s) :
    ∃ y : A, 1 ≤ y ∧ π y = 1 ∧ star a * y * a ≤ (s^2) • y := by
  let x := s⁻¹ • a
  let e := (star x * x - 1)⁺
  have hx : ‖π x‖ ≤ 1 := by
    rw [show π x = s⁻¹ • π a from π.toAlgHom.map_smul_of_tower _ a, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_le_iff₀ hs,mul_one]
    exact hb
  have he := defect_kernel π x hx
  have h : Summable (term x e) := series a e hr hs
  let z := ∑' n, term x e n
  have hz : 0 ≤ z := tsum_nonneg fun _ => conjugate_nonneg (CFC.posPart_nonneg _) _
  have order : star x * (1 + z) * x ≤ 1 + z := by
    have bound : star x * x ≤ 1 + e := by
      rw [add_comm]
      exact sub_le_iff_le_add.mp (CFC.le_posPart
        ((IsSelfAdjoint.of_nonneg (star_mul_self_nonneg x)).sub (IsSelfAdjoint.of_nonneg zero_le_one)))
    rw [mul_add, add_mul, mul_one]
    apply (add_le_add_right bound _).trans
    rw [add_assoc, ← show z = e + star x * z * x from series_shift x e h]
  refine ⟨1+z,le_add_of_nonneg_right hz,?_,?_⟩
  · rw [map_add,map_one,show π z = 0 from series_kernel π x e h he,add_zero]
  have w := smul_le_smul_of_nonneg_left order (sq_nonneg s)
  unfold x at w
  rwa [star_smul, star_trivial, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_smul, mul_assoc (s^2), ← sq, ← mul_pow, mul_inv_cancel₀ hs.ne',
    one_pow, one_smul] at w

#print axioms defect_kernel
#print axioms repair
end Recut
