import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace OrbitField
variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]

def cut (r : ℝ) (x : R) : ℝ := max 0 (min 1 (2 - ‖x‖ / r))

omit [NormedAlgebra ℝ R] in
theorem cut_range (r : ℝ) (x : R) : 0 ≤ cut r x ∧ cut r x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

omit [NormedAlgebra ℝ R] in
theorem cut_in {r : ℝ} (hr : 0 < r) {x : R} (h : ‖x‖ ≤ r) : cut r x = 1 := by
  have hp : ‖x‖ / r ≤ 1 := (div_le_one hr).mpr h
  rw [cut,min_eq_left (by linarith),max_eq_right zero_le_one]

omit [NormedAlgebra ℝ R] in
theorem cut_out {r : ℝ} (hr : 0 < r) {x : R} (h : 2*r ≤ ‖x‖) : cut r x = 0 := by
  have hp : 2 ≤ ‖x‖ / r := (le_div_iff₀ hr).mpr h
  rw [cut,max_eq_left ((min_le_right _ _).trans (by linarith))]

omit [NormedAlgebra ℝ R] in
theorem cut_lip {r : ℝ} (hr : 0 < r) (x y : R) :
    |cut r x - cut r y| ≤ ‖x-y‖ / r := by
  have hn := div_nonneg (norm_nonneg (x-y)) hr.le
  unfold cut
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  apply max_le (by simpa using hn)
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  apply max_le (by simpa using hn)
  rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos hr]
  apply div_le_div_of_nonneg_right _ hr.le
  rw [abs_sub_comm]
  exact abs_norm_sub_norm_le x y

def square (r : ℝ) (x : R) := cut r x • (x^2)

theorem square_norm {r : ℝ} (hr : 0 < r) (x : R) : ‖square r x‖ ≤ 4*r^2 := by
  by_cases h : 2*r ≤ ‖x‖
  · rw [square,cut_out hr h,zero_smul,norm_zero]
    positivity
  rw [square,norm_smul,Real.norm_eq_abs,abs_of_nonneg (cut_range r x).1]
  apply (mul_le_of_le_one_left (norm_nonneg _) (cut_range r x).2).trans
  rw [sq]
  exact (norm_mul_le x x).trans ((mul_self_le_mul_self (norm_nonneg x)
    (le_of_not_ge h)).trans (by linarith))

#print axioms cut_range
#print axioms cut_in
#print axioms cut_out
#print axioms cut_lip
#print axioms square_norm
end OrbitField
