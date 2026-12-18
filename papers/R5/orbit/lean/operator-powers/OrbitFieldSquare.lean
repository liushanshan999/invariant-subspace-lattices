import OrbitFieldCut

set_option autoImplicit false
noncomputable section
namespace OrbitField
variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]
  {r : ℝ}

theorem square_near (hr : 0 < r) {x : R} (hx : ‖x‖ ≤ 2*r) (y : R) :
    ‖square r x - square r y‖ ≤ 8*r*‖x-y‖ := by
  have a : ‖(cut r x - cut r y) • (x^2)‖ ≤ 4*r*‖x-y‖ := by
    rw [norm_smul,Real.norm_eq_abs,sq]
    apply (mul_le_mul (cut_lip hr x y)
      ((norm_mul_le x x).trans (mul_self_le_mul_self (norm_nonneg x) hx))
      (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by field_simp; ring)
  have b : ‖cut r y • (x^2-y^2)‖ ≤ 4*r*‖x-y‖ := by
    by_cases hy : 2*r ≤ ‖y‖
    · rw [cut_out hr hy,zero_smul,norm_zero]
      positivity
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (cut_range r y).1]
    apply (mul_le_of_le_one_left (norm_nonneg _) (cut_range r y).2).trans
    rw [sq_sub_sq]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _))
  rw [square,square,show cut r x • x^2 - cut r y • y^2 =
      (cut r x - cut r y) • x^2 + cut r y • (x^2-y^2) by
        rw [sub_smul,smul_sub,sub_add_sub_cancel]]
  exact (norm_add_le _ _).trans ((add_le_add a b).trans (le_of_eq (by ring)))

theorem square_lip (hr : 0 < r) (x y : R) :
    ‖square r x - square r y‖ ≤ 8*r*‖x-y‖ := by
  by_cases hx : ‖x‖ ≤ 2*r
  · exact square_near hr hx y
  by_cases hy : ‖y‖ ≤ 2*r
  · rw [norm_sub_rev,norm_sub_rev x y]
    exact square_near hr hy x
  rw [square,square,cut_out hr (le_of_not_ge hx),cut_out hr (le_of_not_ge hy),
    zero_smul,zero_smul,sub_zero,norm_zero]
  positivity

variable {E : Type*} [PseudoMetricSpace E] (L w : E → R)
  {A M W : ℝ}

theorem error_lip (hr : 0 < r) (hA : 0 ≤ A)
    (hL : ∀ x, ‖L x‖ ≤ A) (hM : ∀ x y, ‖L x-L y‖ ≤ M*dist x y)
    (hW : ∀ x y, ‖w x-w y‖ ≤ W*dist x y) (x y : E) :
    ‖L x * square r (w x) - L y * square r (w y)‖ ≤
      (4*M*r^2 + 8*A*r*W)*dist x y := by
  rw [show L x * square r (w x) - L y * square r (w y) =
      (L x-L y)*square r (w x) + L y*(square r (w x)-square r (w y)) by ring]
  apply (norm_add_le _ _).trans
  have a := (norm_mul_le (L x-L y) (square r (w x))).trans
    (mul_le_mul (hM x y) (square_norm hr _) (norm_nonneg _) ((norm_nonneg _).trans (hM x y)))
  have b := (norm_mul_le (L y) (square r (w x)-square r (w y))).trans
    (mul_le_mul (hL y) ((square_lip hr _ _).trans
      (mul_le_mul_of_nonneg_left (hW x y) (by positivity))) (norm_nonneg _) hA)
  exact (add_le_add a b).trans (le_of_eq (by ring))

#print axioms square_near
#print axioms square_lip
#print axioms error_lip
end OrbitField
