import OrbitEnergyAverage

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy.SupBatch
open Finset Metric
variable {P E : Type} [SemilatticeSup P] [OrderBot P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {c : Cuts P E} {w : Readout c} {N L j : ℕ} {i : P} {T : ℝ}

variable (b : SupBatch w N L) (t : ∀ j, Traces c i j)

def traced : SupBatch w N L :=
  { b with J := fun j => (t j).J, nonempty := fun j => (t j).nonempty }

def D (x : E) (j : ℕ) := ‖w.G j (b.u j (c.p (j+1) x) - c.p j x)‖

theorem miss (h : N ≤ j) (hl : j < N+L) (x : E)
    (cross : ∀ m I z, ‖w.G m (c.r m I z)‖ ≤ (c.b m - c.b (m+1)) / 2 * ‖z‖)
    (budget : c.b N * ‖x‖ ≤ 2)
    (sep : ∀ I : Idl P, I.val i ≠ true → 4 ≤ gap c w.G x N I) :
    1 - fire ((b.traced t).value j (c.p (j+1) x)) ≤ 8 * b.D x j := by
  have hcost : (c.b N - c.b j) * ‖x‖ ≤ 2 * 1 :=
    (mul_le_mul_of_nonneg_right (sub_le_self _ (c.pos j))
      (norm_nonneg _)).trans (budget.trans_eq (by ring))
  have hr := reach w (t j) h x zero_lt_one cross hcost (by simpa using sep) (w.G N)
    (by intro y z _ _; rw [dist_eq_norm,← map_sub,div_one]; linarith only [norm_nonneg (w.G N (y-z))])
  have hm := miss_point w (t j) h x _ (b.range j h hl (c.p (j+1) x)) zero_lt_one (w.G N)
    (by intro y z _ _; rw [dist_eq_norm,← map_sub,div_one]; linarith only [norm_nonneg (w.G N (y-z))]) hr
  rw [div_one] at hm
  exact hm

theorem average (x : E)
    (cross : ∀ m I z, ‖w.G m (c.r m I z)‖ ≤ (c.b m - c.b (m+1)) / 2 * ‖z‖)
    (budget : c.b N * ‖x‖ ≤ 2)
    (sep : ∀ I : Idl P, I.val i ≠ true → 4 ≤ gap c w.G x N I)
    (bound : ∀ j, N ≤ j → j < N+L → b.D x j ≤ T) :
    ∑ j ∈ Ico N (N+L), (1 - fire ((b.traced t).value j (c.p (j+1) x))) ≤
      L * (8 * T) := by
  calc
    _ ≤ ∑ _j ∈ Ico N (N+L), (8 * T) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨h,hl⟩ := mem_Ico.mp hj
      exact (b.miss t h hl x cross budget sep).trans
        (mul_le_mul_of_nonneg_left (bound j h hl) (by norm_num))
    _ = _ := by simp

#print axioms miss
#print axioms average
#check @average
end OrbitClosed.Energy.SupBatch
