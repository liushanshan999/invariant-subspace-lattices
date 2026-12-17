import OrbitEnergySlots

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy
open OrbitRows.Splice.Geo OrbitField

/-- The gate used in the batch target, including the flat parts. -/
def fire (r : ℝ) : ℝ := 1 - cut (1/2) r

theorem fire_lip (x y : ℝ) : |fire x - fire y| ≤ 2 * |x-y| := by
  rw [fire,fire,sub_sub_sub_cancel_left,abs_sub_comm]
  have h := cut_lip (by norm_num : (0:ℝ) < 1/2) x y
  rw [Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

theorem fire_range (x : ℝ) : 0 ≤ fire x ∧ fire x ≤ 1 := by
  obtain ⟨ha,hb⟩ := cut_range (1/2) x
  exact ⟨sub_nonneg.mpr hb,sub_le_self _ ha⟩

theorem fire_on {x : ℝ} (h : 1 ≤ x) : fire x = 1 := by
  rw [fire,cut_out (by norm_num : (0:ℝ) < 1/2) (show 2*(1/2) ≤ ‖x‖ by
    rw [Real.norm_eq_abs]; linarith only [h,le_abs_self x]),sub_zero]

variable {P E W : Type} [SemilatticeSup P] [OrderBot P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [PseudoMetricSpace W]
  {c : Cuts P E} {w : Readout c} {N L m j : ℕ} {a p B : ℝ}

/-- One representative norm at the starting head, one finite set of
traces for each read. Only the upper comparison is needed for regularity. -/
structure Reader (s : Slots w p) (N : ℕ) (W : Type) [PseudoMetricSpace W] where
  J : ℕ → Finset (Idl P)
  nonempty : ∀ j, (J j).Nonempty
  H : E → W
  cost : ∀ x y, c.p N x = x → c.p N y = y → dist (H x) (H y) ≤ 2 * (‖w.G N (x-y)‖ / s.C N)
  M : Idl P → Set W

variable {s : Slots w p} (r : Reader s N W)

def value (j : ℕ) (x : E) := actual s N j (r.J j) (r.nonempty j) r.H r.M x

def gain (j : ℕ) (z : E × E) := |fire (value r j z.1) - fire (value r j z.2)|

theorem gain_le (b : Batch s N L a) (h : N ≤ j) (hl : j < N+L) (x : E × E) :
    gain r j x ≤ 4 * ((frame s b).read j (j+1) x + Real.exp 2 * gauge s (j+1) x) := by
  have ht := change s b h hl (r.J j) (r.nonempty j) r.H r.cost r.M x
  exact (fire_lip _ _).trans ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring))

def variation (s : Slots w p) (f : ℕ → E → E) (j : ℕ) (z : E × E) :=
  gauge s j (f j z.1,f j z.2)

/-- A(20) from the single-step estimate A(17) on actual pairs of
arguments. The reads are the finite minima of distances to the corrected
prefixes, and future weights are free to vary after the Lth write. -/
theorem batch_lipschitz (b : Batch s N L a) (f : ℕ → E → E) (err : ℕ → ℝ)
    (hb : 0 ≤ B) (dec : Antitone err) (cap : err N ≤ 1) (low : ∀ j, 0 ≤ err j)
    (base : ∀ y, f N y = 0)
    (step : ∀ j, N ≤ j → ∀ z : E × E,
      variation s f (j+1) z ≤
        mix p (s.a j ^ p) (variation s f j (leftPair s j z)) (variation s f j (rightPair c j z)) +
        (if j < N+L then (B / L) * gain r j z else 0) +
        (err j - err (j+1)) * gauge s (j+1) z)
    (h : N ≤ m) (x y : E) :
    ‖w.G m (f m x - f m y)‖ ≤ (8 * Real.exp 2 * B + 1) * ‖w.G m (x-y)‖ := by
  have nonneg (j : ℕ) (z : E × E) : 0 ≤ variation s f j z := gauge_nonneg s _ _
  have hbase (z : E × E) : variation s f N z = 0 := by simp [variation,gauge,base]
  have active (j : ℕ) (hj : N ≤ j) (hl : j < N+L) (z : E × E) :
      variation s f (j+1) z ≤
        mix p (a ^ p) (variation s f j (leftPair s j z)) (variation s f j (rightPair c j z)) +
        (4 * B / L) * ((frame s b).read j (j+1) z + Real.exp 2 * gauge s (j+1) z) +
        (err j - err (j+1)) * gauge s (j+1) z := by
    have hs := step j hj z
    rw [if_pos hl, b.fixed j hj hl] at hs
    refine hs.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
    exact (mul_le_mul_of_nonneg_left (gain_le r b hj hl z)
      (by positivity : 0 ≤ B / L)).trans_eq (by ring)
  have later (j : ℕ) (hj : N+L ≤ j) (K : ℝ) (hk : 0 ≤ K)
      (ih : ∀ z, variation s f j z ≤ K * gauge s j z) (z : E × E) :
      variation s f (j+1) z ≤ (K + (err j - err (j+1))) * gauge s (j+1) z := by
    refine passive s.hp (Real.rpow_nonneg (s.pos j).le p) (gauge_nonneg s j) (nonneg j)
      (gauge_nonneg s (j+1)) hk ih (gauge_split s j) ?_ z
    intro y
    have hs := step j (by omega) y
    rw [if_neg (not_lt.mpr hj),add_zero] at hs
    exact hs
  have ht : ‖w.G m (f m x - f m y)‖ / s.C m ≤
      (8 * Real.exp 2 * B + 1) * (‖w.G m (x-y)‖ / s.C m) :=
    finite_p_A22 (frame s b) (variation s f) err h (x,y) hb nonneg dec hbase active later cap low
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right (s.Cpos m)] at ht
  exact ht

#print axioms fire_lip
#print axioms fire_range
#print axioms fire_on
#print axioms gain_le
#print axioms batch_lipschitz
#check @batch_lipschitz
end OrbitClosed.Energy
