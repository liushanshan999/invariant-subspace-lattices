import OrbitEnergyPayment

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy
open Finset
variable {N L m : ℕ} {p a B K T : ℝ}
  {P E : Type} [SemilatticeSup P] [OrderBot P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {c : Cuts P E} {w : Readout c}

/-- The copy term is measured in the norm of the physical sum, not by
the generally divergent sum of its norms. -/
theorem copy_sum (s : Slots w p) (f : ℕ → E → E) (x : E) (D : ℕ → E)
    (h : N ≤ m) (hk : 0 ≤ K)
    (lip : ∀ j, N ≤ j → ∀ u v, ‖w.G j (f j u - f j v)‖ ≤ K * ‖w.G j (u-v)‖)
    (copy : ∀ j ∈ Ico N m, ‖D j‖ ≤
      s.a j * ‖w.G j (f j (s.u j (c.p (j+1) x)) - f j (c.p j x))‖)
    (disjoint : ‖∑ j ∈ Ico N m, D j‖ ^ p ≤ ∑ j ∈ Ico N m, ‖D j‖ ^ p) :
    ‖∑ j ∈ Ico N m, D j‖ ≤ K * blockTail p (s.D x) N := by
  obtain ⟨ht,hs⟩ := blockTail_bound s.hp (s.Dpos x) (s.disjoint x) h
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hk ht)
    (zero_lt_one.trans_le s.hp), Real.mul_rpow hk ht]
  refine disjoint.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hk _)))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← Real.mul_rpow hk (s.Dpos x j)]
  refine Real.rpow_le_rpow (norm_nonneg _) ((copy j hj).trans ?_) (zero_le_one.trans s.hp)
  rw [Slots.D,mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (lip j (mem_Ico.mp hj).1 _ _) (s.pos j).le

/-- A triangle bound already suffices for the finite-p target term:
its normalized factor is `1/L`, and `a*C N` is small by the scheduler. -/
theorem target_sum (s : Slots w p) (b : Batch s N L a) (y : E) (H : ℕ → E)
    (R : ℕ → ℝ) (hm : N+L ≤ m) (hb : 0 ≤ B)
    (target : ∀ j ∈ Ico N (N+L), ‖w.G j y‖ ≤ B * s.C j)
    (extra : ∀ j ∈ Ico N m, ‖H j‖ ≤ ‖payment N L R j‖ * s.a j * ‖w.G j y‖) :
    ‖∑ j ∈ Ico N m, H j‖ ≤ B * Real.exp 2 * (a * s.C N) := by
  have ha := b.pos
  have hc := s.Cpos N
  have hL : (0:ℝ) < L := by
    have h := b.size.1
    by_contra! hn
    have hl := mul_nonpos_of_nonpos_of_nonneg hn (Real.rpow_nonneg ha.le p)
    linarith only [hl,h]
  have hz : ∀ j ∈ Ico N m, j ∉ Ico N (N+L) → H j = 0 := by
    intro j hj h
    have ht := extra j hj
    rw [payment,if_neg h,norm_zero,zero_mul,zero_mul] at ht
    exact norm_le_zero_iff.mp ht
  rw [← sum_subset (Ico_subset_Ico (le_refl N) hm) hz]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Ico N (N+L), 1 / (L : ℝ) * a * (B * (Real.exp 2 * s.C N)) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨h,hl⟩ := mem_Ico.mp hj
      refine (extra j (mem_Ico.mpr ⟨h,hl.trans_le hm⟩)).trans ?_
      rw [b.fixed j h hl]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (payment_norm R hj) ha.le)
        ((target j hj).trans (mul_le_mul_of_nonneg_left (scale_bound s b h hl.le) hb))
        (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left]
      field_simp
      ring

/-- Maximum norm version. Only the active weights are one: the bound
on the inactive part must still be for the weighted physical block. -/
theorem SupBatch.copy_sum (b : SupBatch w N L) (f : ℕ → E → E) (x : E) (D : ℕ → E)
    (hk : 0 ≤ K) (ht : 0 ≤ T)
    (lip : ∀ j, N ≤ j → ∀ u v, ‖w.G j (f j u - f j v)‖ ≤ K * ‖w.G j (u-v)‖)
    (copy : ∀ j ∈ Ico N m, ‖D j‖ ≤
      b.a j * ‖w.G j (f j (b.u j (c.p (j+1) x)) - f j (c.p j x))‖)
    (bound : ∀ j, N ≤ j → b.a j * b.D x j ≤ T)
    (disjoint : ∀ z : ℝ, 0 ≤ z → (∀ j ∈ Ico N m, ‖D j‖ ≤ z) → ‖∑ j ∈ Ico N m, D j‖ ≤ z) :
    ‖∑ j ∈ Ico N m, D j‖ ≤ K * T := by
  refine disjoint _ (mul_nonneg hk ht) fun j hj => ?_
  have h := (mem_Ico.mp hj).1
  refine (copy j hj).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (bound j h) hk))
  rw [SupBatch.D,mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (lip j h _ _) (b.pos j)

theorem SupBatch.target_sum (b : SupBatch w N L) (y : E) (H : ℕ → E) (R : ℕ → ℝ)
    (hb : 0 ≤ B) (target : ∀ j ∈ Ico N (N+L), ‖w.G j y‖ ≤ B)
    (extra : ∀ j ∈ Ico N m, ‖H j‖ ≤ ‖Energy.payment N L R j‖ * b.a j * ‖w.G j y‖)
    (disjoint : ∀ z : ℝ, 0 ≤ z → (∀ j ∈ Ico N m, ‖H j‖ ≤ z) → ‖∑ j ∈ Ico N m, H j‖ ≤ z) :
    ‖∑ j ∈ Ico N m, H j‖ ≤ B / (L : ℝ) := by
  refine disjoint _ (by positivity) fun j hj => (extra j hj).trans ?_
  by_cases h : j ∈ Ico N (N+L)
  · rw [b.fixed j (mem_Ico.mp h).1 (mem_Ico.mp h).2,mul_one]
    exact (mul_le_mul (payment_norm R h) (target j h) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  rw [Energy.payment,if_neg h,norm_zero,zero_mul,zero_mul]
  positivity

#print axioms copy_sum
#print axioms target_sum
#print axioms SupBatch.copy_sum
#print axioms SupBatch.target_sum
#check @copy_sum
#check @target_sum
end OrbitClosed.Energy
