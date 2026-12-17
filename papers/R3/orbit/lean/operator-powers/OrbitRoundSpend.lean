import OrbitRoundBudget

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Round
open Filter Topology Finset
variable (cap : ℕ → ℝ) (ok : ∀ j, 0 < cap j)

include ok in
theorem decrease : Antitone (b cap) := by
  apply antitone_nat_of_succ_le
  intro j
  exact sub_nonneg.mp ((exact_debit cap ok j).symm ▸ (cost_bounds j (ok j)).1.le)

include ok in
theorem nonneg (n : ℕ) : 0 ≤ b cap n :=
  tsum_nonneg fun k => (cost_bounds (k+n) (ok _)).1.le

include ok in
/-- Control an arbitrary interval using only the costs in that interval,
without requiring later steps to use the same weight. -/
theorem interval {N m : ℕ} (h : N ≤ m) {t : ℝ} (ht : 0 ≤ t)
    (bound : ∀ j, N ≤ j → j < m → min (cap j) (a j) ≤ t) :
    b cap N - b cap m ≤ (1/2:ℝ)^(N+4)*t := by
  have telescope (q : ℕ) (l : N ≤ q) (u : q ≤ m) :
      b cap N - b cap q ≤ ((1/2:ℝ)^(N+4) - (1/2:ℝ)^(q+4))*t := by
    induction q, l using Nat.le_induction with
    | base => simp
    | succ q l prev =>
      have dec : b cap q - b cap (q+1) ≤ (1/2:ℝ)^(q+5)*t := by
        rw [exact_debit cap ok]
        exact mul_le_mul_of_nonneg_left (bound q l u) (by positivity)
      rw [show q+1+4 = q+4+1 by omega,pow_succ (1/2:ℝ) (q+4)]
      rw [pow_succ (1/2:ℝ) (q+4)] at dec
      linarith only [dec,prev (by omega)]
  exact (telescope _ h le_rfl).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) ht)

include ok in
theorem remaining (N : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ j, N ≤ j → min (cap j) (a j) ≤ t) :
    b cap N ≤ (1/2:ℝ)^(N+4)*t := by
  have lim : Tendsto (fun n => b cap N - b cap n) atTop (𝓝 (b cap N)) := by
    simpa using (tendsto_const_nhds (x := b cap N)).sub (vanish cap)
  exact le_of_tendsto lim ((eventually_ge_atTop N).mono fun _ hn =>
    interval cap ok hn ht (fun j hj _ => h j hj))

include ok in
theorem small_budget : b cap 0 ≤ 1 := by
  have h := remaining cap ok 0 zero_le_one (fun j _ => (min_le_right _ _).trans (bounds j).2)
  exact h.trans (by norm_num)

include ok in
theorem spent {k j : ℕ} (hj : beginFinite k ≤ j) (hl : j ≤ beginMax k) :
    b cap (beginFinite k) - b cap j ≤ weight k := by
  have h := interval cap ok hj (weight_pos k).le (fun i hi lt =>
    (min_le_right _ _).trans (finite_weight hi (lt.trans_le hl)).le)
  exact h.trans (mul_le_of_le_one_left (weight_pos k).le
    (pow_le_one₀ (by norm_num) (by norm_num)))

#print axioms decrease
#print axioms nonneg
#print axioms interval
#print axioms remaining
#print axioms small_budget
#print axioms spent
end OrbitSeq.Round
