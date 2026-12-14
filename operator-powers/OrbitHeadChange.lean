import OrbitSeqLink

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open OrbitRows
variable (p : Scale) {X : Type} [Fintype X] (i : X ↪ ℕ)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ))

/-- Zero extension would have a kernel. The complement instead carries
the identity, while all finite comparisons still use the original chart. -/
def changeAt : Space p →L[ℂ] Space p :=
  lift p i G.toLinearMap + (ContinuousLinearMap.id ℂ (Space p) - cut p i)

theorem change_apply (x : Space p) :
    changeAt p i G x = put p i (G (read p i x)) + (x - cut p i x) := rfl

theorem change_put (v : X → ℂ) :
    changeAt p i G (put p i v) = put p i (G v) := by
  rw [change_apply,cut,ContinuousLinearMap.comp_apply,read_put,sub_self,add_zero]

theorem change_read (x : Space p) :
    read p i (changeAt p i G x) = G (read p i x) := by
  rw [change_apply,map_add,read_put,map_sub,cut,ContinuousLinearMap.comp_apply,
    read_put,sub_self,add_zero]

theorem change_inv (x : Space p) :
    changeAt p i G.symm (changeAt p i G x) = x := by
  rw [change_apply,change_read,G.symm_apply_apply,cut,ContinuousLinearMap.comp_apply,
    change_read,change_apply,cut,ContinuousLinearMap.comp_apply]
  abel

theorem inverse_lower {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F H : E →L[ℂ] E) (h : ∀ x, F (H x) = x) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : E, ‖x‖ ≤ K * ‖H x‖ := by
  refine ⟨‖F‖ + 1,add_pos_of_nonneg_of_pos (norm_nonneg F) zero_lt_one,?_⟩
  intro x
  have hh := F.le_opNorm (H x)
  rw [h] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

theorem change_lower : ∃ K : ℝ, 0 < K ∧ ∀ x : Space p, ‖x‖ ≤ K * ‖changeAt p i G x‖ :=
  inverse_lower (changeAt p i G.symm) (changeAt p i G) (change_inv p i G)

theorem change_size (x : Space p) :
    size p (G (read p i x)) ≤ ‖changeAt p i G x‖ := by
  rw [← change_read]
  exact read_le _ _ _

variable {Y : Type} [Fintype Y] [DecidableEq Y] (j : Y ↪ ℕ)
    (H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ))

theorem change_rect (D : (Y → ℂ) →ₗ[ℂ] (X → ℂ)) {b : ℝ} (hb : 0 ≤ b)
    (h : Bound (coeff (G.toLinearMap.comp (D.comp H.symm.toLinearMap))) b)
    (x : Space p) :
    ‖changeAt p i G (liftRect p j i D x)‖ ≤ b * ‖changeAt p j H x‖ := by
  change ‖changeAt p i G (put p i (D (read p j x)))‖ ≤ _
  rw [change_put,put_norm]
  have u := schur p _ hb h (H (read p j x))
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at u
  exact u.trans (mul_le_mul_of_nonneg_left (change_size p j H x) hb)

#print axioms change_apply
#print axioms change_put
#print axioms change_read
#print axioms change_inv
#print axioms inverse_lower
#print axioms change_lower
#print axioms change_size
#print axioms change_rect
end OrbitSeq
