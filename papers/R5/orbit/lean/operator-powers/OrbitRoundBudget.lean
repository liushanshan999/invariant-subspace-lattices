import OrbitRoundActive

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Round
open Filter Topology Finset

/-- Only the cap available at the present step is used. -/
def cost (j : ℕ) (cap : ℝ) := (1/2:ℝ)^(j+5) * min cap (a j)

theorem cost_bounds (j : ℕ) {cap : ℝ} (h : 0 < cap) :
    0 < cost j cap ∧ cost j cap < (1/2:ℝ)^(j+4) * cap ∧
    cost j cap < (1/2:ℝ)^(j+4) * a j ∧ cost j cap ≤ (1/2:ℝ)^(j+5) := by
  have pos := lt_min h (bounds j).1
  have half : (1/2:ℝ)^(j+5) < (1/2:ℝ)^(j+4) := by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
  have lt := mul_lt_mul_of_pos_right half pos
  refine ⟨mul_pos (by positivity) pos,lt.trans_le ?_,lt.trans_le ?_,?_⟩
  · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  exact mul_le_of_le_one_right (by positivity) ((min_le_right _ _).trans (bounds j).2)

variable (cap : ℕ → ℝ) (ok : ∀ j, 0 < cap j)

def debit (j : ℕ) := cost j (cap j)

def b (j : ℕ) := ∑' k : ℕ, debit cap (k+j)

include ok in
theorem finite_expense : Summable (debit cap) := by
  have geo := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact Summable.of_nonneg_of_le (fun j => (cost_bounds j (ok j)).1.le)
    (fun j => (cost_bounds j (ok j)).2.2.2) ((summable_nat_add_iff 5).mpr geo)

theorem vanish : Tendsto (b cap) atTop (𝓝 0) := tendsto_sum_nat_add _

include ok in
theorem exact_debit (j : ℕ) : b cap j - b cap (j+1) = cost j (cap j) := by
  have h := ((summable_nat_add_iff j).mpr (finite_expense cap ok)).tsum_eq_zero_add
  rw [sub_eq_iff_eq_add]
  have e (k : ℕ) : k+1+j = k+(j+1) := by omega
  simpa only [zero_add,e] using h

#print axioms cost_bounds
#print axioms finite_expense
#print axioms vanish
#print axioms exact_debit
end OrbitSeq.Round
