import JoinLimit

set_option autoImplicit false
noncomputable section
namespace JoinBudget

def tol (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
def w (n : ℕ) : ℝ := 2 - tol n
def β (n : ℕ) : ℝ := (w (n+1) - w n) / 2

theorem tol_pos (n : ℕ) : 0 < tol n := by
  unfold tol
  positivity

theorem tol_anti : Antitone tol := by
  intro m n h
  exact one_div_le_one_div_of_le (by positivity) (add_le_add_right (Nat.cast_le.mpr h) 1)

theorem tol_zero : Filter.Tendsto tol Filter.atTop (nhds 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem w_pos (n : ℕ) : 0 < w n := by
  have h := tol_anti (Nat.zero_le n)
  rw [show tol 0 = 1 by simp [tol]] at h
  exact sub_pos.mpr (h.trans_lt one_lt_two)

theorem w_cap (n : ℕ) : w n ≤ 2 := sub_le_self _ (tol_pos n).le

theorem beta_pos (n : ℕ) : 0 < β n := by
  apply half_pos
  apply sub_pos.mpr
  unfold w tol
  apply sub_lt_sub_left
  apply one_div_lt_one_div_of_lt (by positivity)
  rw [Nat.cast_succ]
  linarith

/-- The same bounded weight controls every cut, with no infinite product. -/
theorem step (n : ℕ) {x : ℝ} (h : x ≤ 1 + β n) : w n * x ≤ w (n+1) := by
  apply (mul_le_mul_of_nonneg_left h (w_pos n).le).trans
  rw [mul_add, mul_one]
  have he := mul_le_mul_of_nonneg_right (w_cap n) (beta_pos n).le
  unfold β at he ⊢
  linarith only [he]

/-- Pick a tail bound after both the nilpotence degree and the coefficient cost are known. -/
theorem shrink (n d : ℕ) (C : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ v : ℝ, 0 < v ∧ v ≤ r/2 ∧ v ≤ tol n ∧
      (d:ℝ) * v ≤ tol n ^ d ∧ C * v ≤ tol n := by
  have h := tol_pos n
  obtain ⟨v,hv,hsmall⟩ := exists_pos_mul_lt
    (lt_min (half_pos hr) (lt_min h (pow_pos h d))) (max 1 (max (d:ℝ) C))
  have h1 := (mul_le_mul_of_nonneg_right (le_max_left _ _) hv.le).trans hsmall.le
  rw [one_mul,le_min_iff,le_min_iff] at h1
  have h2 := (mul_le_mul_of_nonneg_right (le_max_right _ _) hv.le).trans hsmall.le
  have hd := (mul_le_mul_of_nonneg_right (le_max_left _ _) hv.le).trans h2
  have hc := (mul_le_mul_of_nonneg_right (le_max_right _ _) hv.le).trans h2
  exact ⟨v,hv,h1.1,h1.2.1,(le_min_iff.mp (le_min_iff.mp hd).2).2,
    (le_min_iff.mp (le_min_iff.mp hc).2).1⟩

#print axioms tol_pos
#print axioms tol_anti
#print axioms tol_zero
#print axioms w_pos
#print axioms w_cap
#print axioms beta_pos
#print axioms step
#print axioms shrink
end JoinBudget
