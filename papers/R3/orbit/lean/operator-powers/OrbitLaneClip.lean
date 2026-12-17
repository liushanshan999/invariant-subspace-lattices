import OrbitLaneWeights

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open OrbitField
variable {X E : Type} [Fintype X] [PseudoMetricSpace E] {r : ℝ}

def clip (r : ℝ) (u : X → ℂ) := cut r ‖u‖ • u

theorem clip_out (hr : 0 < r) (u : X → ℂ) (h : 2*r ≤ ‖u‖) : clip r u = 0 := by
  rw [clip,cut_out hr (by simpa only [norm_norm] using h : 2*r ≤ ‖‖u‖‖),zero_smul]

theorem clip_lip (hr : 0 < r) (u v : X → ℂ) :
    ‖clip r u - clip r v‖ ≤ 3*‖u-v‖ := by
  have step (x y : X → ℂ) (hy : ‖y‖ ≤ 2*r) :
      ‖clip r x - clip r y‖ ≤ 3*‖x-y‖ := by
    have hc : |cut r ‖x‖ - cut r ‖y‖| ≤ ‖x-y‖/r :=
      (cut_lip hr _ _).trans (div_le_div_of_nonneg_right (abs_norm_sub_norm_le x y) hr.le)
    rw [show clip r x - clip r y =
        cut r ‖x‖ • (x-y) + (cut r ‖x‖ - cut r ‖y‖) • y by
      rw [smul_sub,sub_smul,sub_add_sub_cancel]; rfl]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (cut_range r ‖x‖).1]
    apply (add_le_add (mul_le_of_le_one_left (norm_nonneg _) (cut_range r ‖x‖).2)
      (mul_le_mul hc hy (norm_nonneg _) (by positivity))).trans
    exact le_of_eq (by field_simp; ring)
  by_cases h : ‖v‖ ≤ 2*r
  · exact step u v h
  by_cases k : ‖u‖ ≤ 2*r
  · rw [norm_sub_rev,norm_sub_rev u v]
    exact step v u k
  rw [clip_out hr _ (le_of_not_ge k),clip_out hr _ (le_of_not_ge h),sub_zero,norm_zero]
  positivity

theorem clip_input {K : Set E} (hc : IsCompact K)
    (z : E → X → ℂ) {L : NNReal} (hl : LipschitzWith L z) :
    ∃ z' : E → X → ℂ, BoundedField z' ∧ ∀ x ∈ K, z' x = z x := by
  obtain ⟨A,ha⟩ := hc.exists_bound_of_continuousOn hl.continuous.continuousOn
  let r := |A| + 1
  have hr : 0 < r := by unfold r; positivity
  refine ⟨fun x => clip r (z x),⟨max (2*r) (3*L),by positivity,?_,?_⟩,?_⟩
  · intro x
    apply le_trans _ (le_max_left _ _)
    change ‖clip r (z x)‖ ≤ 2*r
    by_cases h : 2*r ≤ ‖z x‖
    · rw [clip_out hr _ h,norm_zero]; positivity
    rw [clip,norm_smul,Real.norm_eq_abs,abs_of_nonneg (cut_range _ _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cut_range _ _).2).trans (le_of_not_ge h)
  · intro x y
    apply (clip_lip hr _ _).trans
    rw [← dist_eq_norm]
    apply (mul_le_mul_of_nonneg_left (hl.dist_le_mul x y) (by norm_num : (0:ℝ) ≤ 3)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  intro x hx
  have h : ‖‖z x‖‖ ≤ r := by
    rw [norm_norm]
    exact (ha x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  simp only [clip,cut_in hr h,one_smul]

#print axioms clip_out
#print axioms clip_lip
#print axioms clip_input
end OrbitRows.Splice.Geo
