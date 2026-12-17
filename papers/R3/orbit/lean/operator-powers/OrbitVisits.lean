import OrbitLimit

set_option autoImplicit false
noncomputable section
namespace OrbitLimit
open Filter Topology

/-- One-step data for the low powers. `R j c` bounds the power in both
coordinate systems; using the physical norm alone would not be sufficient.
The sharper first-power recurrence uses the bound on the shift weights. -/
structure Tower (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  P : ℕ → E → E
  S : ℕ → E →L[ℂ] E
  w : ℕ → ℝ
  d : ℕ → ℕ
  R : ℕ → ℕ → ℝ
  L : ℝ
  vanish : Tendsto w atTop (𝓝 0)
  dec : Antitone w
  small : w 0 ≤ 1
  trunc : ∀ x, Tendsto (fun m => P m x) atTop (𝓝 x)
  contract : ∀ m x, ‖P m x‖ ≤ ‖x‖
  nested : ∀ n j, n ≤ j → ∀ x, P j (P n x) = P n x
  grow : Monotone d
  first : 1 < d 0
  major : ∀ j c, c < d j → ‖S j ^ c‖ ≤ R j c
  init : R 0 1 ≤ L
  single : ∀ j, R (j+1) 1 ≤ max (R j 1) L + (w j - w (j+1))
  power : ∀ j c, 0 < c → c < d j → R (j+1) c ≤ max (R j c) 2 + (w j - w (j+1))
  move : ∀ j c, 0 < c → c < d j → ∀ x,
    dist ((S (j+1) ^ c) (P j x)) ((S j ^ c) (P j x)) ≤ (w j - w (j+1)) * ‖x‖

namespace Tower
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (t : Tower E)

theorem nonneg (j : ℕ) : 0 ≤ t.w j :=
  le_of_tendsto t.vanish ((eventually_ge_atTop j).mono fun _ h => t.dec h)

theorem accumulate (f : ℕ → ℝ) (m : ℕ) (A B : ℝ) (hab : A ≤ B) (start : f m ≤ B)
    (step : ∀ j, m ≤ j → f (j+1) ≤ max (f j) A + (t.w j - t.w (j+1)))
    (l : ℕ) (hl : m ≤ l) : f l ≤ B + (t.w m - t.w l) := by
  induction l, hl using Nat.le_induction with
  | base => simpa using start
  | succ j hj ih =>
    apply (step j hj).trans
    have h := max_le ih (hab.trans (le_add_of_nonneg_right (sub_nonneg.mpr (t.dec hj))))
    linarith only [h]

theorem propagate (n m c : ℕ) (hn : n ≤ m) (hc : 0 < c) (hd : c < t.d m)
    (l : ℕ) (hl : m ≤ l) (x : E) :
    dist ((t.S l ^ c) (t.P n x)) ((t.S m ^ c) (t.P n x)) ≤ (t.w m - t.w l) * ‖x‖ := by
  induction l, hl using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have h := t.move j c hc (hd.trans_le (t.grow hj)) (t.P n x)
    rw [t.nested n j (hn.trans hj) x] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left (t.contract n x)
      (sub_nonneg.mpr (t.dec (Nat.le_succ j))))
    refine (dist_triangle _ ((t.S j ^ c) (t.P n x)) _).trans ?_
    rw [← sub_add_sub_cancel (t.w m) (t.w j) (t.w (j+1)), add_mul, add_comm]
    exact add_le_add ih h'

def sections : Sections E where
  P := t.P
  S := t.S
  w := t.w
  C := t.L + t.w 0
  vanish := t.vanish
  pos := t.nonneg
  trunc := t.trunc
  bound := by
    intro j
    have h := t.accumulate (fun l => t.R l 1) 0 t.L t.L le_rfl t.init
      (fun l _ => t.single l) j (Nat.zero_le _)
    have h' := t.major j 1 (t.first.trans_le (t.grow (Nat.zero_le _)))
    rw [pow_one] at h'
    exact h'.trans (h.trans (by linarith only [t.nonneg j]))
  step := by
    intro n j hn x
    simpa only [pow_one] using t.propagate n j 1 hn Nat.one_pos
      (t.first.trans_le (t.grow (Nat.zero_le _))) (j+1) (Nat.le_succ _) x

/-- Only the conversion at level `m+1` is specified. -/
def Turn (m c : ℕ) (u v : ℂ) : Prop :=
  0 < c ∧ c < t.d (m+1) ∧ t.R (m+1) c ≤ 20 ∧ ‖v‖ ≤ 2 ∧
  ∀ x, dist ((t.S (m+1) ^ c) (t.P m x)) (u • t.P m x + v • t.S m (t.P m x)) ≤
    (t.w m - t.w (m+1)) * ‖x‖

theorem turn_later {m c : ℕ} {u v : ℂ} (turn : t.Turn m c u v)
    (j : ℕ) (hj : m+1 ≤ j) :
    ‖t.S j ^ c‖ ≤ 21 ∧
      ∀ x, dist ((t.S j ^ c) (t.P m x)) (u • t.P m x + v • t.S j (t.P m x))
        ≤ 3 * t.w m * ‖x‖ := by
  obtain ⟨hc,hd,hR,hv,hx⟩ := turn
  constructor
  · apply (t.major j c (hd.trans_le (t.grow hj))).trans
    apply (t.accumulate (fun l => t.R l c) (m+1) 2 20 (by norm_num) hR
      (fun l hl => t.power l c hc (hd.trans_le (t.grow hl))) j hj).trans
    linarith only [t.nonneg j, t.dec (Nat.zero_le (m+1)), t.small]
  intro x
  have h1 := t.propagate m (m+1) c (Nat.le_succ _) hc hd j hj x
  have h2 := t.sections.on_head m j (Nat.le_of_succ_le hj) x
  change dist (t.S j (t.P m x)) (t.S m (t.P m x)) ≤ (t.w m - t.w j) * ‖x‖ at h2
  have h3 : dist (u • t.P m x + v • t.S m (t.P m x))
      (u • t.P m x + v • t.S j (t.P m x)) ≤ 2 * ((t.w m - t.w j) * ‖x‖) := by
    rw [dist_add_left, dist_comm, dist_smul₀]
    exact mul_le_mul hv h2 dist_nonneg (by norm_num)
  refine (dist_triangle _ ((t.S (m+1) ^ c) (t.P m x)) _).trans ?_
  apply (add_le_add h1 ((dist_triangle _ (u • t.P m x + v • t.S m (t.P m x)) _).trans
    (add_le_add (hx x) h3))).trans
  linarith only [mul_nonneg (t.nonneg j) (norm_nonneg x)]

theorem change_coefficients {m c : ℕ} {u v : ℂ} (turn : t.Turn m c u v)
    (a b : ℂ) (j : ℕ) (hj : m+1 ≤ j) (x : E) :
    dist ((t.S j ^ c) (t.P m x)) (a • t.P m x + b • t.S j (t.P m x)) ≤
      (3 * t.w m + (‖u-a‖ + ‖v-b‖ * t.sections.C)) * ‖x‖ := by
  have hn : ‖t.S j (t.P m x)‖ ≤ t.sections.C * ‖x‖ :=
    ((t.S j).le_opNorm _).trans (mul_le_mul (t.sections.bound j) (t.contract m x)
      (norm_nonneg _) ((norm_nonneg _).trans (t.sections.bound j)))
  refine (dist_triangle _ (u • t.P m x + v • t.S j (t.P m x)) _).trans ?_
  rw [add_mul]
  refine add_le_add ((t.turn_later turn j hj).2 x) ?_
  rw [dist_eq_norm, add_sub_add_comm, ← sub_smul, ← sub_smul, add_mul, mul_assoc]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (t.contract m x) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hn (norm_nonneg _))

end Tower

variable {I : Type} {F : I → Type} [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℂ (F i)]

/-- A single finite step at arbitrary accuracy and height, common to all
spaces. In particular, this does not stipulate any limits of powers. -/
def Frequent (t : ∀ i, Tower (F i)) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ a b : ℂ, ‖a‖ + ‖b‖ ≤ 2 →
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ m n : ℕ, ∃ u v : ℂ,
      k ≤ m ∧ k ≤ n ∧ ‖u-a‖ ≤ ε ∧ ‖v-b‖ ≤ ε ∧ ∀ i, (t i).Turn m (q*n) u v

theorem visits_of_frequent (t : ∀ i, Tower (F i)) (h : Frequent t)
    (q : ℕ) (hq : 0 < q) : Visits (fun i => (t i).sections) q := by
  intro a b hab
  choose m n u v H using fun k : ℕ =>
    h q hq a b hab k (1 / ((k : ℝ) + 1)) (by positivity)
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono (fun k => (H k).1) tendsto_id
  have hn : Tendsto n atTop atTop := tendsto_atTop_mono (fun k => (H k).2.1) tendsto_id
  have hu : Tendsto (fun k => ‖u k - a‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun k => (H k).2.2.1)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Tendsto (fun k => ‖v k - b‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun k => (H k).2.2.2.1)
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨m,n,hm,hn,fun i => ⟨fun k => 3 * (t i).w (m k) +
    (‖u k - a‖ + ‖v k - b‖ * (t i).sections.C), ?_, ?_⟩⟩
  · simpa only [Function.comp_def, mul_zero, zero_mul, add_zero] using
      ((((t i).vanish.comp hm).const_mul 3).add (hu.add (hv.mul_const (t i).sections.C)))
  intro k
  filter_upwards [eventually_ge_atTop (m k+1)] with j hj
  have turn := (H k).2.2.2.2 i
  rw [← pow_mul]
  exact ⟨((t i).turn_later turn j hj).1, (t i).change_coefficients turn a b j hj⟩

open Polynomial

theorem realize_tower [∀ i, CompleteSpace (F i)] (t : ∀ i, Tower (F i)) (h : Frequent t) :
    ∃ T : ∀ i, F i →L[ℂ] F i,
      (∀ i, ‖T i‖ ≤ (t i).L + (t i).w 0) ∧
      (∀ i x, Tendsto (fun j => (t i).S j x) atTop (𝓝 (T i x))) ∧
      ∀ q : ℕ, 0 < q → (∀ p, OrbitPower.Approx T q p) ∧
        ∀ i (x : F i) (N : ℕ), closure {y | ∃ n : ℕ, N ≤ n ∧ ((T i ^ q) ^ n) x = y} =
          closure (Set.range fun p : ℂ[X] => aeval (T i) p x) :=
  realize_orbits _ (visits_of_frequent t h)

#print axioms Tower.nonneg
#print axioms Tower.accumulate
#print axioms Tower.propagate
#print axioms Tower.turn_later
#print axioms Tower.change_coefficients
#print axioms visits_of_frequent
#print axioms realize_tower
#check @realize_tower
end OrbitLimit
