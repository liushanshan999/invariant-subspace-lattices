import OrbitLaneWrite

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Finset Build OrbitField
variable {E X Y J : Type} [PseudoMetricSpace E] [Fintype X] [Fintype Y]
    {v w : E → X → ℂ} {A D : ℝ}

theorem field_map (L : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (hv : BoundedField v) :
    BoundedField (fun x => L (v x)) := by
  obtain ⟨M,hm,h,l⟩ := hv
  let U := L.toContinuousLinearMap
  refine ⟨‖U‖ * M,by positivity,?_,?_⟩
  · intro x
    exact (U.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h x) (norm_nonneg _))
  intro x y
  rw [← map_sub,mul_assoc]
  exact (U.le_opNorm _).trans (mul_le_mul_of_nonneg_left (l x y) (norm_nonneg _))

theorem row_norm [DecidableEq X] (L : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (hd : 0 ≤ D)
    (h : Bound (fun i => L (unitCol i)) D) (z : X → ℂ) : ‖L z‖ ≤ D * ‖z‖ := by
  have eq : z = ∑ i, z i • unitCol i := by
    funext i
    simp [unitCol,Finset.sum_apply]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  conv_lhs => rw [eq]
  rw [map_sum,Finset.sum_apply]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.2 j) (norm_nonneg z))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i _
  rw [map_smul,Pi.smul_apply,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (norm_nonneg _)

theorem field_error [DecidableEq X] (L : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (hd : 0 ≤ D)
    (h : Bound (fun i => L (unitCol i)) D) (hv : TinyVector v A) :
    TinyVector (fun x => L (v x)) (D * A) := by
  constructor
  · intro x
    exact (row_norm L hd h _).trans (mul_le_mul_of_nonneg_left (hv.1 x) hd)
  intro x y
  rw [← map_sub,mul_assoc]
  exact (row_norm L hd h _).trans (mul_le_mul_of_nonneg_left (hv.2 x y) hd)

theorem field_sub (hv : TinyVector v A) (hw : TinyVector w D) :
    TinyVector (fun x => v x - w x) (A+D) := by
  constructor
  · intro x
    exact (norm_sub_le _ _).trans (add_le_add (hv.1 x) (hw.1 x))
  intro x y
  rw [sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hv.2 x y) (hw.2 x y))

theorem sum_fields (s : Finset J) (u : J → E → X → ℂ) {ε : ℝ} (he : 0 < ε)
    (h : ∀ i ∈ s, TinyVector (u i) (ε / (1 + s.card))) :
    TinyVector (fun x => ∑ i ∈ s, u i x) ε := by
  have b : (s.card : ℝ) * (ε / (1 + s.card)) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  constructor
  · intro x
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum fun i hi => (h i hi).1 x).trans
    simpa only [sum_const,nsmul_eq_mul] using b
  intro x y
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun i hi => (h i hi).2 x y).trans
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right b dist_nonneg

#print axioms field_map
#print axioms row_norm
#print axioms field_error
#print axioms field_sub
#print axioms sum_fields
end OrbitRows.Splice.Geo
