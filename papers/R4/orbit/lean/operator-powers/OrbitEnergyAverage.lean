import OrbitEnergyMiss

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy
open Finset Filter Topology

variable {p a T : ℝ} {N L m : ℕ} {d D : ℕ → ℝ}

/-- A(24): a small active weight need not be inverted in the conclusion.
The averaging length pays for that loss, also when `p = 1`. -/
theorem average_loss (hp : 1 ≤ p) (ha : 0 < a) (hl : 1 ≤ L * a ^ p)
    (hT : 0 ≤ T) (hd : ∀ j ∈ Ico N (N+L), 0 ≤ d j)
    (miss : ∀ j ∈ Ico N (N+L), a * d j ≤ 8 * D j)
    (mass : ∑ j ∈ Ico N (N+L), D j ^ p ≤ T ^ p) :
    ∑ j ∈ Ico N (N+L), d j ≤ L * (8 * T) := by
  have hlen : 0 < L := by
    by_contra! h
    norm_num [show L = 0 by omega] at hl
  have hpow : a ^ p * ∑ j ∈ Ico N (N+L), d j ^ p ≤
      a ^ p * (1 * L * (8 * T) ^ p) := by
    calc
      _ ≤ (8:ℝ) ^ p * ∑ j ∈ Ico N (N+L), D j ^ p := by
        rw [mul_sum,mul_sum]
        refine sum_le_sum fun j hj => ?_
        have hD := nonneg_of_mul_nonneg_right
          ((mul_nonneg ha.le (hd j hj)).trans (miss j hj)) (by norm_num : (0:ℝ) < 8)
        rw [← Real.mul_rpow ha.le (hd j hj),← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) hD]
        exact Real.rpow_le_rpow (mul_nonneg ha.le (hd j hj)) (miss j hj) (zero_le_one.trans hp)
      _ ≤ (8 * T) ^ p := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) hT]
        exact mul_le_mul_of_nonneg_left mass (by positivity)
      _ ≤ _ := (le_mul_of_one_le_left (Real.rpow_nonneg (by positivity : 0 ≤ 8*T) p)
        hl).trans_eq (by ring)
  have h := sum_bound _ _ hp hd hlen (le_refl (1:ℝ)) (by positivity : 0 ≤ 8*T)
    (by simp) (le_of_mul_le_mul_left hpow (Real.rpow_pos_of_pos ha p))
  simpa only [one_mul] using h

def blockTail (p : ℝ) (D : ℕ → ℝ) (N : ℕ) :=
  ((∑' j, D j ^ p) - ∑ j ∈ range N, D j ^ p) ^ (1/p)

theorem blockTail_zero (hp : 1 ≤ p) (hs : Summable fun j => D j ^ p) :
    Tendsto (blockTail p D) atTop (𝓝 0) := by
  have h := tendsto_const_nhds (x := ∑' j, D j ^ p) |>.sub hs.hasSum.tendsto_sum_nat
  rw [sub_self] at h
  have ht := one_div_pos.mpr (zero_lt_one.trans_le hp)
  simpa only [blockTail,Real.zero_rpow ht.ne'] using h.rpow_const (.inr ht.le)

theorem blockTail_bound (hp : 1 ≤ p) (hD : ∀ j, 0 ≤ D j)
    (hs : Summable fun j => D j ^ p) (h : N ≤ m) :
    0 ≤ blockTail p D N ∧ ∑ j ∈ Ico N m, D j ^ p ≤ blockTail p D N ^ p := by
  have hsum : ∑ j ∈ Ico N m, D j ^ p ≤ (∑' j, D j ^ p) - ∑ j ∈ range N, D j ^ p := by
    rw [le_sub_iff_add_le',sum_range_add_sum_Ico _ h]
    exact hs.sum_le_tsum _ (fun j _ => Real.rpow_nonneg (hD j) _)
  have ht := (sum_nonneg fun j _ => Real.rpow_nonneg (hD j) p).trans hsum
  unfold blockTail
  rw [one_div,Real.rpow_inv_rpow ht (zero_lt_one.trans_le hp).ne']
  exact ⟨Real.rpow_nonneg ht _,hsum⟩

variable {P E W : Type} [SemilatticeSup P] [OrderBot P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [PseudoMetricSpace W]
  {c : Cuts P E} {w : Readout c} {i : P}

theorem finite_average (s : Slots w p) (b : Batch s N L a) (t : ∀ j, Traces c i j)
    (x : E) (hu : ∀ j, N ≤ j → j < N+L → ∀ z, c.p j (s.u j z) = s.u j z)
    (cross : ∀ m I z, ‖w.G m (c.r m I z)‖ ≤ (c.b m - c.b (m+1)) / 2 * ‖z‖)
    (budget : c.b N * ‖x‖ ≤ 2) (sep : ∀ I : Idl P, I.val i ≠ true → 4 * s.C N ≤ gap c w.G x N I)
    (H : E → W) (lower : ∀ y z, c.p N y = y → c.p N z = z →
      ‖w.G N (y-z)‖ / s.C N ≤ 2 * dist (H y) (H z))
    (upper : ∀ y z, c.p N y = y → c.p N z = z →
      dist (H y) (H z) ≤ 2 * (‖w.G N (y-z)‖ / s.C N)) :
    ∑ j ∈ Ico N (N+L), (1 - fire (value (traceReader s N t H upper) j (c.p (j+1) x))) ≤
      L * (8 * blockTail p (s.D x) N) := by
  obtain ⟨ht,hs⟩ := blockTail_bound s.hp (s.Dpos x) (s.disjoint x) (Nat.le_add_right N L)
  refine average_loss s.hp b.pos b.size.1 ht (fun j _ => sub_nonneg.mpr (fire_range _).2) ?_ hs
  intro j hj
  obtain ⟨h,hl⟩ := mem_Ico.mp hj
  exact finite_miss s b t h hl x (hu j h hl _) cross budget sep H lower upper

#print axioms average_loss
#print axioms blockTail_zero
#print axioms blockTail_bound
#print axioms finite_average
#check @finite_average
end OrbitClosed.Energy
