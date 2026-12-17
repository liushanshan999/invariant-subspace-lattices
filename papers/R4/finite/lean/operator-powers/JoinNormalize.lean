import JoinSlots

set_option autoImplicit false
noncomputable section
namespace JoinNormalize

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- A common rescaling preserves the degree set and does not increase the price. -/
theorem normalize (W D : K →L[ℂ] K) (J : Finset ℕ) (c : ℕ → ℂ) {C δ : ℝ}
    (hδ : 0 < δ) (hD : ‖D‖ ≤ 1) (hp : (∑ j ∈ J, ‖c j‖ * (j:ℝ)) ≤ C)
    (h : ‖(∑ j ∈ J, c j • W^j) - D‖ < δ/2) :
    ∃ a : ℕ → ℂ, (∑ j ∈ J, ‖a j‖ * (j:ℝ)) ≤ C ∧
      ‖∑ j ∈ J, a j • W^j‖ ≤ 1 ∧ ‖(∑ j ∈ J, a j • W^j) - D‖ < δ := by
  let Q := ∑ j ∈ J, c j • W^j
  let r := 1 + δ/2
  have hr : 0 < r := by unfold r; positivity
  have hr1 : 1 ≤ r := by unfold r; linarith
  have ha : ‖(r⁻¹:ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact inv_le_one_of_one_le₀ hr1
  have hQ : ‖Q‖ ≤ r := by
    have H := norm_add_le (Q-D) D
    rw [sub_add_cancel] at H
    change ‖Q-D‖ < δ/2 at h
    unfold r
    linarith
  refine ⟨fun j => (r⁻¹:ℝ) • c j, le_trans ?_ hp, ?_⟩
  · refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) ha
  · have eq : (∑ j ∈ J, ((r⁻¹:ℝ) • c j) • W^j) = (r⁻¹:ℝ) • Q := by
      simp only [Q, Finset.smul_sum, smul_assoc]
    rw [eq]
    have hQ' : ‖(r⁻¹:ℝ) • Q‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]
      exact hQ
    refine ⟨hQ',?_⟩
    have hdiff : Q - (r⁻¹:ℝ) • Q = (δ/2) • ((r⁻¹:ℝ) • Q) := by
      have id : r • ((r⁻¹:ℝ) • Q) = Q := smul_inv_smul₀ hr.ne' _
      conv_lhs => lhs; rw [← id]
      rw [show r = 1 + δ/2 from rfl, add_smul, one_smul, add_sub_cancel_left]
    have hsmall : ‖Q - (r⁻¹:ℝ) • Q‖ ≤ δ/2 := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hQ'
    have H := norm_add_le ((r⁻¹:ℝ) • Q - Q) (Q - D)
    rw [sub_add_sub_cancel, norm_sub_rev _ Q] at H
    change ‖Q-D‖ < δ/2 at h
    linarith only [H,hsmall,h]

#print axioms normalize
end JoinNormalize
