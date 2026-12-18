import OrbitEnergyPrefix

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy
open OrbitRows.Splice.Geo Finset Metric
variable {P E W : Type} [SemilatticeSup P] [OrderBot P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [PseudoMetricSpace W]
  {c : Cuts P E} {w : Readout c} {N L m j : ℕ} {a p : ℝ}

/-- A batch uses constant weight only for those L steps which write a
fresh target. No restriction is placed on future difference blocks. -/
structure Batch (s : Slots w p) (N L : ℕ) (a : ℝ) : Prop where
  pos : 0 < a
  size : 1 ≤ L * a^p ∧ L * a^p ≤ 2
  fixed : ∀ j, N ≤ j → j < N + L → s.a j = a
  spent : ∀ j, N ≤ j → j < N + L → c.b N - c.b j ≤ a
  contract : ∀ x, ‖w.G N (c.p N x)‖ ≤ ‖w.G N x‖

variable (s : Slots w p)

def gauge (m : ℕ) (z : E × E) := ‖w.G m (z.1-z.2)‖ / s.C m

def leftPair (m : ℕ) (z : E × E) := (s.u m z.1, s.u m z.2)

def rightPair (c : Cuts P E) (m : ℕ) (z : E × E) := (c.p m z.1,c.p m z.2)

theorem gauge_nonneg (m : ℕ) (z : E × E) : 0 ≤ gauge s m z :=
  div_nonneg (norm_nonneg _) (s.Cpos _).le

theorem gauge_split (m : ℕ) (z : E × E) :
    front (s.a m ^ p) * gauge s m (leftPair s m z)^p +
      back (s.a m ^ p) * gauge s m (rightPair c m z)^p ≤ gauge s (m+1) z ^ p := by
  have ht : 0 < 1 + s.a m ^ p := by have := s.pos m; positivity
  have hc := s.Cpos m
  have hp := zero_lt_one.trans_le s.hp
  unfold leftPair rightPair gauge front back
  simp only [← map_sub]
  rw [Real.div_rpow (norm_nonneg _) hc.le, Real.div_rpow (norm_nonneg _) hc.le,
    Real.div_rpow (norm_nonneg _) (s.Cpos _).le,s.Cstep,
    Real.mul_rpow hc.le (by positivity),one_div p,Real.rpow_inv_rpow ht.le hp.ne']
  refine le_trans ?_ (div_le_div_of_nonneg_right (s.blocks m (z.1-z.2)) (by positivity))
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv]; ring)

theorem nested_head (c : Cuts P E) (h : N ≤ j) (x : E) : c.p N (c.p j x) = c.p N x := by
  induction j, h using Nat.le_induction generalizing x with
  | base => exact c.idem _ _
  | succ j h ih => rw [← ih (c.p (j+1) x),c.nested,ih]

variable (b : Batch s N L a)

def frame (b : Batch s N L a) : Frame (fun _ => E × E) N L p (a ^ p) where
  hp := s.hp
  ht := Real.rpow_nonneg b.pos.le _
  size := b.size
  g := gauge s
  rem _ z := ‖w.G N (c.p N (z.1-z.2))‖ / s.C N
  u := leftPair s
  v := rightPair c
  pos := gauge_nonneg s
  posRem _ _ := div_nonneg (norm_nonneg _) (s.Cpos _).le
  start z := div_le_div_of_nonneg_right (b.contract _) (s.Cpos N).le
  right j h _ z := by simp only [rightPair,← map_sub,nested_head c h]
  split j h hl z := by rw [← b.fixed j h hl]; exact gauge_split s j z

include b in
theorem scale_bound (h : N ≤ j) (hl : j ≤ N+L) : s.C j ≤ Real.exp 2 * s.C N := by
  refine normal_growth s.hp b.pos.le s.Cpos ?_ b.size.2 h hl
  intro m hm hh
  rw [s.Cstep,b.fixed m hm hh]

include b in
theorem front_bound (h : N ≤ j) (hl : j < N+L) (z : E × E) :
    a * ‖w.G j (s.u j z.1 - s.u j z.2)‖ / s.C N ≤ Real.exp 2 * gauge s (j+1) z := by
  rw [← map_sub]
  have ht : a * ‖w.G j (s.u j (z.1 - z.2))‖ ≤ ‖w.G (j+1) (z.1-z.2)‖ := by
    rw [← Real.rpow_le_rpow_iff (mul_nonneg b.pos.le (norm_nonneg _)) (norm_nonneg _)
      (zero_lt_one.trans_le s.hp), Real.mul_rpow b.pos.le (norm_nonneg _), ← b.fixed j h hl]
    exact (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)).trans
      (s.blocks j (z.1-z.2))
  apply (div_le_iff₀ (s.Cpos N)).mpr
  rw [mul_right_comm]
  have hh := mul_le_mul_of_nonneg_right (scale_bound s b (Nat.le_succ_of_le h) hl)
    (gauge_nonneg s (j+1) z)
  refine le_trans ?_ hh
  rw [gauge,mul_div_cancel₀ _ (s.Cpos _).ne']
  exact ht

/-- The readout of (16), with possibly different ideal traces at every
step. A representative seminorm is encoded by a map H at the starting head. -/
def actual (N j : ℕ) (J : Finset (Idl P)) (hJ : J.Nonempty) (H : E → W)
    (M : Idl P → Set W) (x : E) :=
  minGap J hJ (fun I y => H (c.prod N j I y)) M (s.u j x)

theorem change (b : Batch s N L a) (h : N ≤ j) (hl : j < N+L)
    (J : Finset (Idl P)) (hJ : J.Nonempty) (H : E → W)
    (cost : ∀ x y, c.p N x = x → c.p N y = y →
      dist (H x) (H y) ≤ 2 * (‖w.G N (x-y)‖ / s.C N))
    (M : Idl P → Set W) (z : E × E) :
    |actual s N j J hJ H M z.1 - actual s N j J hJ H M z.2| ≤
      2 * ((frame s b).read j (j+1) z + Real.exp 2 * gauge s (j+1) z) := by
  rw [Frame.charge]
  exact (corrected w h (s.Cpos N) (b.spent j h hl) J hJ H cost M
    (s.u j z.1) (s.u j z.2)).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (front_bound s b h hl z)) (by norm_num))

#print axioms gauge_nonneg
#print axioms gauge_split
#print axioms nested_head
#print axioms scale_bound
#print axioms front_bound
#print axioms change
#check @change
end OrbitClosed.Energy
