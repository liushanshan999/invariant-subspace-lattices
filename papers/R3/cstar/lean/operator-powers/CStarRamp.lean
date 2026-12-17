import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace CStarRamp
open Finset

section Algebra
variable {A : Type*} [Ring A]

/-- An ordered expansion. In a nonzero word the indices of successive
summands must increase strictly, including when their supports touch. -/
theorem staircase (N : A) (f : ℕ → A) (n : ℕ)
    (decomp : N = ∑ j ∈ range n, f j)
    (sep : ∀ i j, j ≤ i → f i * f j = 0) : N ^ (n+1) = 0 := by
  have kill (k i : ℕ) (hi : n ≤ i + k) : f i * N ^ k = 0 ∨ n ≤ i := by
    induction k generalizing i with
    | zero =>
      exact Or.inr (by omega)
    | succ k ih =>
      left
      rw [pow_succ', ← mul_assoc]
      nth_rw 1 [decomp]
      rw [mul_sum, sum_mul]
      refine sum_eq_zero fun j hj => ?_
      by_cases hji : j ≤ i
      · rw [sep i j hji, zero_mul]
      · have h := (ih j (by omega)).resolve_right (not_le.mpr (mem_range.mp hj))
        rw [mul_assoc, h, mul_zero]
  rw [pow_succ']
  nth_rw 1 [decomp]
  rw [sum_mul]
  refine sum_eq_zero fun i hi => ?_
  exact (kill n i (by omega)).resolve_right (not_le.mpr (mem_range.mp hi))

theorem ramp_nil (a : A) (l r : ℕ → A) (n : ℕ)
    (gap : ∀ i j, j ≤ i → r i * l j = 0) :
    (∑ i ∈ range n, l i * a * r i) ^ (n+1) = 0 := by
  refine staircase _ (fun i => l i * a * r i) n rfl ?_
  intro i j h
  rw [mul_assoc (l i * a), ← mul_assoc (r i), ← mul_assoc (r i), gap i j h,
    zero_mul, zero_mul, mul_zero]

end Algebra

/-- `cut d j y` is the part of `[0,y]` in `[j*d,(j+1)*d]`. -/
def cut (d : ℝ) (j : ℕ) (y : ℝ) : ℝ := min d (max 0 (y - j*d))

def prev (d : ℝ) (j : ℕ) (y : ℝ) : ℝ :=
  match j with
  | 0 => d
  | k + 1 => cut d k y

theorem cut_continuous (d : ℝ) (j : ℕ) : Continuous (cut d j) :=
  continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))

theorem cut_bounds {d : ℝ} (hd : 0 ≤ d) (j : ℕ) (y : ℝ) :
    0 ≤ cut d j y ∧ cut d j y ≤ d :=
  ⟨le_min hd (le_max_left _ _),min_le_left _ _⟩

theorem cut_gap {d : ℝ} (hd : 0 ≤ d) {i j : ℕ} (h : j ≤ i) (y : ℝ) :
    cut d i y * (d - prev d j y) = 0 := by
  cases j with
  | zero => simp [prev]
  | succ k =>
    by_cases hi : y ≤ i*d
    · rw [cut, max_eq_left (sub_nonpos.mpr hi), min_eq_right hd, zero_mul]
    · have hk : (k : ℝ) + 1 ≤ i := by exact_mod_cast h
      have h' : d ≤ y - k*d := by
        linarith only [mul_le_mul_of_nonneg_right hk hd, hi]
      have ck : cut d k y = d := min_eq_left (h'.trans (le_max_right _ _))
      rw [prev, ck, sub_self, mul_zero]

theorem cut_sum {d y : ℝ} (hd : 0 ≤ d) (hy : 0 ≤ y) (n : ℕ) :
    ∑ i ∈ range n, cut d i y = min y (n*d) := by
  induction n with
  | zero => simp [min_eq_right hy]
  | succ n ih =>
    rw [sum_range_succ, ih, cut, Nat.cast_succ, add_mul, one_mul]
    by_cases h : y ≤ n*d
    · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), min_eq_right hd,
        add_zero, min_eq_left (h.trans (le_add_of_nonneg_right hd))]
    · rw [min_eq_right (le_of_not_ge h), max_eq_right (by linarith)]
      by_cases h' : y ≤ n*d+d
      · rw [min_eq_right (show y - n*d ≤ d by linarith), min_eq_left h']
        linarith
      · rw [min_eq_left (show d ≤ y - n*d by linarith), min_eq_right (le_of_not_ge h')]

theorem cut_squares {d y : ℝ} (hd : 0 ≤ d) (hy : 0 ≤ y) (n : ℕ) :
    ∑ i ∈ range n, cut d i y ^ 2 ≤ d * y := by
  calc
    _ ≤ ∑ i ∈ range n, d * cut d i y := by
      refine sum_le_sum fun i _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (cut_bounds hd i y).2 (cut_bounds hd i y).1
    _ ≤ _ := by
      rw [← mul_sum, cut_sum hd hy]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) hd

theorem prev_squares {d y : ℝ} (hd : 0 ≤ d) (hy : 1 ≤ y) (n : ℕ) :
    ∑ i ∈ range n, prev d i y ^ 2 ≤ (1+d) * (d * y) := by
  have hy' : 0 ≤ y := le_trans zero_le_one hy
  cases n with
  | zero =>
    rw [sum_range_zero]
    exact mul_nonneg (add_nonneg zero_le_one hd) (mul_nonneg hd hy')
  | succ n =>
    rw [sum_range_succ']
    simp only [prev]
    linarith only [cut_squares hd hy' n, mul_le_mul_of_nonneg_left hy (sq_nonneg d)]

theorem normalized {d y : ℝ} (hd : 0 < d) (hy : 1 ≤ y) (n : ℕ)
    (wide : y ≤ n*d) :
    (∑ i ∈ range n, cut d i y / y) = 1 ∧
    (∑ i ∈ range n, prev d i y ^ 2 / (d*y)) ≤ 1+d ∧
    (∑ i ∈ range n, cut d i y ^ 2 / (d*y)) ≤ 1 := by
  have hp := lt_of_lt_of_le zero_lt_one hy
  simp only [← Finset.sum_div, cut_sum hd.le hp.le n, min_eq_left wide, div_self hp.ne',
    true_and]
  exact ⟨(div_le_iff₀ (mul_pos hd hp)).mpr (prev_squares hd.le hy n),
    (div_le_one (mul_pos hd hp)).mpr (cut_squares hd.le hp.le n)⟩

#print axioms staircase
#print axioms ramp_nil
#print axioms cut_continuous
#print axioms cut_bounds
#print axioms cut_gap
#print axioms cut_sum
#print axioms cut_squares
#print axioms prev_squares
#print axioms normalized
end CStarRamp
