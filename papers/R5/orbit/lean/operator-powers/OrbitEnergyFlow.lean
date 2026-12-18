import OrbitEnergyLedger

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy.Frame
open Finset
variable {E : ℕ → Type} {N L m : ℕ} {p t A B K : ℝ} (s : Frame E N L p t)

theorem length_pos (h : 1 ≤ L * t) : 0 < L := by
  by_contra! hL
  norm_num [Nat.eq_zero_of_le_zero hL] at h

theorem contraction (hm : N ≤ m) (hl : m < N+L) (x : E (m+1)) :
    mix p t (s.g m (s.u m x)) (s.g m (s.v m x)) ≤ s.g (m+1) x := by
  rw [← Real.rpow_le_rpow_iff (mix_nonneg p s.ht (s.pos _ _) (s.pos _ _))
    (s.pos _ _) (zero_lt_one.trans_le s.hp),mix_power s.hp s.ht (s.pos _ _) (s.pos _ _)]
  exact s.split m hm hl x

def reads (m : ℕ) (x : E m) := ∑ j ∈ Ico N m, s.read j m x

theorem reads_nonneg (m : ℕ) (x : E m) : 0 ≤ s.reads m x :=
  sum_nonneg fun j _ => s.read_nonneg j m x

theorem reads_next (hm : N ≤ m) (x : E (m+1)) :
    s.reads (m+1) x = (∑ j ∈ Ico N m,
      mix p t (s.read j m (s.u m x)) (s.read j m (s.v m x))) + s.rem m (s.u m x) := by
  rw [reads,sum_Ico_succ_top hm,s.charge]
  exact congrArg (fun a => a + s.rem m (s.u m x))
    (sum_congr rfl fun j hj => s.carry (mem_Ico.mp hj).2 x)

/-- The contribution of each old read is propagated by its own p-mean;
there is no loss on the inherited Lipschitz coefficient. -/
theorem copy (hm : N ≤ m) (hl : m < N+L) (x : E (m+1)) (f : E m → ℝ)
    (pos : ∀ y, 0 ≤ f y) (ha : 0 ≤ A) (hk : 0 ≤ K)
    (bound : ∀ y, f y ≤ A * s.reads m y + K * s.g m y) :
    mix p t (f (s.u m x)) (f (s.v m x)) + A * s.rem m (s.u m x) ≤
      A * s.reads (m+1) x + K * s.g (m+1) x := by
  let u := s.u m x
  let v := s.v m x
  have h := (mix_mono s.hp s.ht (pos u) (pos v) (bound u) (bound v)).trans
    (mix_add s.hp s.ht (mul_nonneg ha (s.reads_nonneg _ _)) (mul_nonneg ha (s.reads_nonneg _ _))
      (mul_nonneg hk (s.pos _ _)) (mul_nonneg hk (s.pos _ _)))
  rw [mix_scale s.hp s.ht (s.reads_nonneg _ _) (s.reads_nonneg _ _) ha,
    mix_scale s.hp s.ht (s.pos _ _) (s.pos _ _) hk] at h
  have hread := mix_sum (Ico N m) (fun j => s.read j m u) (fun j => s.read j m v)
    s.hp s.ht (fun j => s.read_nonneg j m u) (fun j => s.read_nonneg j m v)
  have hh := h.trans (add_le_add (mul_le_mul_of_nonneg_left hread ha)
    (mul_le_mul_of_nonneg_left (s.contraction hm hl x) hk))
  rw [s.reads_next hm,mul_add,add_right_comm _ (A * s.rem m (s.u m x))]
  exact add_le_add hh le_rfl

variable (f : ∀ m, E m → ℝ) (err : ℕ → ℝ)

/-- Active finite-p steps: A pays for the ordinary return, B for the
readout correction. `err` is a decreasing error reserve. -/
theorem active (hm : N ≤ m) (hl : m ≤ N+L) (x : E m)
    (pos : ∀ j y, 0 ≤ f j y) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (dec : Antitone err) (base : ∀ y, f N y = 0)
    (step : ∀ j, N ≤ j → j < N+L → ∀ y,
      f (j+1) y ≤ mix p t (f j (s.u j y)) (f j (s.v j y)) + A * s.rem j (s.u j y) +
        (B + (err j - err (j+1))) * s.g (j+1) y) :
    f m x ≤ A * s.reads m x + (B * (↑(m-N) : ℝ) + (err N - err m)) * s.g m x := by
  induction m, hm using Nat.le_induction with
  | base => simp [base,reads]
  | succ m h ih =>
    let K := B * (↑(m-N) : ℝ) + (err N - err m)
    have hk : 0 ≤ K := add_nonneg (by positivity) (sub_nonneg.mpr (dec h))
    have hc := s.copy h hl x (f m) (pos m) ha hk (ih (by omega))
    refine (step m h hl x).trans ((add_le_add hc le_rfl).trans_eq ?_)
    rw [show m+1-N = m-N+1 by omega,Nat.cast_add,Nat.cast_one]
    unfold K
    ring

/-- The normalized fields are uniformly Lipschitz at all subsequent
levels, even though the weights can change after the active window. -/
theorem uniform (hm : N ≤ m) (x : E m) (pos : ∀ j y, 0 ≤ f j y) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (dec : Antitone err) (base : ∀ y, f N y = 0)
    (step : ∀ j, N ≤ j → j < N+L → ∀ y,
      f (j+1) y ≤ mix p t (f j (s.u j y)) (f j (s.v j y)) + A * s.rem j (s.u j y) +
        (B + (err j - err (j+1))) * s.g (j+1) y)
    (after : ∀ j, N+L ≤ j → ∀ M : ℝ, 0 ≤ M → (∀ y, f j y ≤ M * s.g j y) →
      ∀ y, f (j+1) y ≤ (M + (err j - err (j+1))) * s.g (j+1) y) :
    f m x ≤ (A * (Real.exp 2 * L) + B * L + (err N - err m)) * s.g m x := by
  have during (j : ℕ) (hj : N ≤ j) (hj' : j ≤ N+L) (y : E j) :
      f j y ≤ (A * (Real.exp 2 * L) + B * L + (err N - err j)) * s.g j y := by
    have hsize : (↑(j-N) : ℝ) ≤ L := Nat.cast_le.mpr (by omega)
    refine (s.active f err hj hj' y pos ha hb dec base step).trans ?_
    rw [add_assoc,add_mul (A * (Real.exp 2 * L)),mul_assoc A]
    exact add_le_add (mul_le_mul_of_nonneg_left (s.average hj hj' y) ha)
      (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hsize hb) le_rfl)
        (s.pos _ _))
  rcases le_total m (N+L) with hl|hl
  · exact during m hm hl x
  clear hm
  induction m, hl using Nat.le_induction with
  | base => exact during _ (by omega) le_rfl x
  | succ m h ih =>
    have hk : 0 ≤ A * (Real.exp 2 * L) + B * L + (err N - err m) :=
      add_nonneg (by positivity) (sub_nonneg.mpr (dec (by omega)))
    exact (after m h _ hk ih x).trans_eq (by ring)

#print axioms length_pos
#print axioms contraction
#print axioms reads_nonneg
#print axioms reads_next
#print axioms copy
#print axioms active
#print axioms uniform
#check @uniform
end OrbitClosed.Energy.Frame
