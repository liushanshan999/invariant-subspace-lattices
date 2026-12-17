import OrbitEnergySupMiss

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy
open Finset
variable {N L j m : ℕ} {p a T : ℝ}

/-- Coefficient of the target vector in the physical head. -/
def payment (N L : ℕ) (R : ℕ → ℝ) (j : ℕ) : ℂ :=
  if j ∈ Ico N (N+L) then ((fire (R j) / L : ℝ) : ℂ) else 0

theorem payment_norm (R : ℕ → ℝ) (h : j ∈ Ico N (N+L)) :
    ‖payment N L R j‖ ≤ 1 / (L : ℝ) := by
  rw [payment,if_pos h,Complex.norm_real,Real.norm_of_nonneg
    (div_nonneg (fire_range _).1 (Nat.cast_nonneg _))]
  exact div_le_div_of_nonneg_right (fire_range _).2 (Nat.cast_nonneg _)

/-- No loss occurs after the active segment, no matter how far the sum
is continued. This is the coefficient appearing in `Batches.work`. -/
theorem payment_error (R : ℕ → ℝ) (h : 0 < L) (hm : N+L ≤ m)
    (avg : ∑ j ∈ Ico N (N+L), (1 - fire (R j)) ≤ L * T) :
    ‖(∑ j ∈ Ico N m, payment N L R j) - 1‖ ≤ T := by
  have hL : (0:ℝ) < L := by exact_mod_cast h
  have hs : ∑ j ∈ Ico N m, payment N L R j =
      (((∑ j ∈ Ico N (N+L), fire (R j)) / L : ℝ) : ℂ) := by
    rw [← sum_subset (Ico_subset_Ico (le_refl N) hm)
      (show ∀ j ∈ Ico N m, j ∉ Ico N (N+L) → payment N L R j = 0 by
        intro j _ hj; rw [payment,if_neg hj]),Finset.sum_div,Complex.ofReal_sum]
    exact sum_congr rfl fun j hj => if_pos hj
  have hd : 1 - (∑ j ∈ Ico N (N+L), fire (R j)) / L =
      (∑ j ∈ Ico N (N+L), (1 - fire (R j))) / L := by
    rw [sum_sub_distrib,sub_div]
    simp [div_self hL.ne']
  rw [hs,norm_sub_rev,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,hd,Real.norm_of_nonneg
      (div_nonneg (sum_nonneg fun j _ => sub_nonneg.mpr (fire_range _).2) hL.le)]
  exact (div_le_iff₀ hL).mpr (avg.trans_eq (mul_comm _ _))

variable {P E W : Type} [SemilatticeSup P] [OrderBot P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [PseudoMetricSpace W]
  {c : Cuts P E} {w : Readout c} {i : P}

theorem finite_payment (s : Slots w p) (b : Batch s N L a) (t : ∀ j, Traces c i j)
    (x : E) (hu : ∀ j, N ≤ j → j < N+L → ∀ z, c.p j (s.u j z) = s.u j z)
    (cross : ∀ m I z, ‖w.G m (c.r m I z)‖ ≤ (c.b m - c.b (m+1)) / 2 * ‖z‖)
    (budget : c.b N * ‖x‖ ≤ 2) (sep : ∀ I : Idl P, I.val i ≠ true → 4 * s.C N ≤ gap c w.G x N I)
    (H : E → W) (lower : ∀ y z, c.p N y = y → c.p N z = z →
      ‖w.G N (y-z)‖ / s.C N ≤ 2 * dist (H y) (H z))
    (upper : ∀ y z, c.p N y = y → c.p N z = z →
      dist (H y) (H z) ≤ 2 * (‖w.G N (y-z)‖ / s.C N)) (hm : N+L ≤ m) :
    ‖(∑ j ∈ Ico N m, payment N L
      (fun j => value (traceReader s N t H upper) j (c.p (j+1) x)) j) - 1‖ ≤
        8 * blockTail p (s.D x) N := by
  have hl : 0 < L := by
    by_contra! hn
    have h := b.size.1
    norm_num [show L = 0 by omega] at h
  exact payment_error _ hl hm (finite_average s b t x hu cross budget sep H lower upper)

theorem SupBatch.payment (b : SupBatch w N L) (t : ∀ j, Traces c i j) (x : E)
    (cross : ∀ m I z, ‖w.G m (c.r m I z)‖ ≤ (c.b m - c.b (m+1)) / 2 * ‖z‖)
    (budget : c.b N * ‖x‖ ≤ 2)
    (sep : ∀ I : Idl P, I.val i ≠ true → 4 ≤ gap c w.G x N I)
    (bound : ∀ j, N ≤ j → j < N+L → b.D x j ≤ T) (hm : N+L ≤ m) :
    ‖(∑ j ∈ Ico N m, payment N L
      (fun j => (b.traced t).value j (c.p (j+1) x)) j) - 1‖ ≤ 8 * T :=
  payment_error _ b.length hm (b.average t x cross budget sep bound)

#print axioms payment_norm
#print axioms payment_error
#print axioms finite_payment
#print axioms SupBatch.payment
#check @finite_payment
end OrbitClosed.Energy
