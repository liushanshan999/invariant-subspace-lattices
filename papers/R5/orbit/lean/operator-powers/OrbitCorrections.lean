import OrbitIdeals

set_option autoImplicit false
noncomputable section
namespace OrbitClosed
open Filter Topology Set
variable {P : Type} [SemilatticeSup P] [OrderBot P]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The single-level data for a corrected physical truncation. The budget is
charged only to the new geometric coordinates, not to the full product. -/
structure Cuts (P E : Type) [SemilatticeSup P] [OrderBot P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] where
  L : ℕ → Idl P → Submodule ℂ E
  traces : ℕ → Finset P
  grow : Monotone traces
  trace : ∀ n I J, (∀ i ∈ traces n, I.val i = J.val i) → L n I = L n J
  closed : ∀ n I, IsClosed (L n I : Set E)
  mono : ∀ n I J, Below I J → L n I ≤ L n J
  inc : ∀ I n, L n I ≤ L (n+1) I
  p : ℕ → E →L[ℂ] E
  contract : ∀ n, ‖p n‖ ≤ 1
  nested : ∀ n x, p n (p (n+1) x) = p n x
  idem : ∀ n x, p n (p n x) = p n x
  trunc : ∀ x, Tendsto (fun n => p n x) atTop (𝓝 x)
  support : ∀ n I x, x ∈ L n I → p n x = x
  b : ℕ → ℝ
  dec : Antitone b
  cap : b 0 ≤ 1
  vanish : Tendsto b atTop (𝓝 0)
  r : ℕ → Idl P → E →L[ℂ] E
  read : ∀ n I x, r n I (p (n+1) x) = r n I x
  range : ∀ n I x, p n (r n I x) = r n I x
  skip : ∀ n I x, r n I (p n x) = 0
  small : ∀ n I, ‖r n I‖ ≤ (b n - b (n+1)) / 2
  localTrace : ∀ n I J, (∀ i ∈ traces (n+1), I.val i = J.val i) → r n I = r n J
  retreat : ∀ n I x, x ∈ L (n+1) I → p n x + r n I x ∈ L n I
  test : ℕ → P → E →ₗ[ℂ] E
  miss : ∀ n i J, J.val i ≠ true → ∀ x ∈ L n J, test n i x = 0
  hit : ∀ I i, I.val i = true → i ≠ ⊥ → ∀ᶠ n in atTop, ∃ x ∈ L n I, test n i x ≠ 0

namespace Cuts
variable (c : Cuts P E)

theorem pos (n : ℕ) : 0 ≤ c.b n :=
  le_of_tendsto c.vanish ((eventually_ge_atTop n).mono fun _ h => c.dec h)

/-- The domain of each finite matrix is extended to the whole space by zero.
For `m < n` a harmless constant makes the definition total. -/
def prod (n : ℕ) : ℕ → Idl P → E →L[ℂ] E
  | 0, _ => c.p n
  | m+1, I => if n ≤ m then (prod n m I).comp (c.p m + c.r m I) else c.p n

theorem start (n : ℕ) (I : Idl P) : c.prod n n I = c.p n := by
  cases n with
  | zero => rfl
  | succ n => rw [prod, if_neg (Nat.not_succ_le_self n)]

theorem next (n m : ℕ) (I : Idl P) (h : n ≤ m) (x : E) :
    c.prod n (m+1) I x = c.prod n m I (c.p m x + c.r m I x) := by
  rw [prod, if_pos h]
  rfl

theorem absorb (n m : ℕ) (I : Idl P) (h : n ≤ m) (x : E) :
    c.prod n m I (c.p m x) = c.prod n m I x := by
  cases m with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact c.idem 0 x
  | succ m =>
    rcases h.eq_or_lt with rfl | h'
    · rw [c.start, c.idem]
    have hm := Nat.le_of_lt_succ h'
    rw [c.next n m I hm, c.next n m I hm, c.nested, c.read]

/-- This is the summand of (7a); replacing `prod n m I` by `p n`
would erase contributions supported on earlier geometric blocks. -/
theorem increment (n m : ℕ) (I : Idl P) (h : n ≤ m) :
    c.prod n (m+1) I - c.prod n m I = (c.prod n m I).comp (c.r m I) := by
  ext x
  rw [ContinuousLinearMap.sub_apply,c.next n m I h,map_add,c.absorb n m I h,
    add_sub_cancel_left]
  rfl

theorem telescoping (n m : ℕ) (I : Idl P) (h : n ≤ m) :
    c.prod n m I - c.p n =
      ∑ j ∈ Finset.Ico n m, (c.prod n j I).comp (c.r j I) := by
  induction m, h using Nat.le_induction with
  | base => simp [c.start]
  | succ m h ih =>
    rw [Finset.sum_Ico_succ_top h, ← ih, ← c.increment n m I h,
      add_comm (c.prod n m I - c.p n), sub_add_sub_cancel]

theorem bound (n m : ℕ) (I : Idl P) (h : n ≤ m) :
    ‖c.prod n m I‖ ≤ 1 + (c.b n - c.b m) := by
  induction m, h using Nat.le_induction with
  | base => simpa only [c.start, sub_self, add_zero] using c.contract n
  | succ m h ih =>
    have hh : ‖c.prod n m I‖ ≤ 2 := by
      linarith only [ih,c.pos m,c.dec (Nat.zero_le n),c.cap]
    have ht := norm_add_le (c.prod n (m+1) I - c.prod n m I) (c.prod n m I)
    rw [sub_add_cancel, c.increment n m I h] at ht
    have hb := ((c.prod n m I).opNorm_comp_le (c.r m I)).trans
      (mul_le_mul hh (c.small m I) (norm_nonneg _) (by norm_num))
    linarith only [ht, hb, ih]

theorem step (n m : ℕ) (I : Idl P) (h : n ≤ m) :
    dist (c.prod n (m+1) I) (c.prod n m I) ≤ c.b m - c.b (m+1) := by
  rw [dist_eq_norm,c.increment n m I h]
  have hh : ‖c.prod n m I‖ ≤ 2 := by
    linarith only [c.bound n m I h,c.pos m,c.dec (Nat.zero_le n),c.cap]
  exact ((c.prod n m I).opNorm_comp_le (c.r m I)).trans
    ((mul_le_mul hh (c.small m I) (norm_nonneg _) (by norm_num)).trans (by linarith))

theorem finite (n m : ℕ) (I J : Idl P)
    (eq : ∀ i ∈ c.traces m, I.val i = J.val i) : c.prod n m I = c.prod n m J := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hl := ih (fun i hi => eq i (c.grow (Nat.le_succ m) hi))
    simp only [prod, hl, c.localTrace m I J eq]

theorem increasing (I : Idl P) : Monotone (fun n => c.L n I) :=
  monotone_nat_of_le_succ (c.inc I)

theorem fixes (n m : ℕ) (I J : Idl P) (h : n ≤ m) (x : E) (hx : x ∈ c.L n J) :
    c.prod n m I x = x := by
  induction m, h using Nat.le_induction with
  | base => rw [c.start, c.support n J x hx]
  | succ m h ih =>
    have hp := c.support m J x (c.increasing J h hx)
    have hz := c.skip m I x
    rw [hp] at hz
    rw [c.next n m I h, hp, hz, add_zero, ih]

theorem maps (n m : ℕ) (I : Idl P) (h : n ≤ m) (x : E) (hx : x ∈ c.L m I) :
    c.prod n m I x ∈ c.L n I := by
  induction m, h using Nat.le_induction generalizing x with
  | base => rw [c.start, c.support n I x hx]; exact hx
  | succ m h ih =>
    rw [c.next n m I h]
    exact ih _ (c.retreat m I x hx)

def heads : FiniteHeads P E where
  L := c.L
  traces := c.traces
  trace := c.trace
  closed := c.closed
  mono := c.mono
  increasing := fun I _ _ h => c.increasing I h
  approx := c.prod
  finite := c.finite
  b := c.b
  pos := c.pos
  vanish := c.vanish
  step := c.step
  trunc := by
    intro I x
    simpa only [c.start] using (c.trunc x)
  fixes := c.fixes
  maps := c.maps
  test := c.test
  miss := c.miss
  hit := c.hit

theorem bound_apply (n m : ℕ) (I : Idl P) (h : n ≤ m) (x : E) :
    ‖c.prod n m I x - c.p n x‖ ≤ (c.b n - c.b m) * ‖x‖ := by
  have he : ‖c.prod n m I - c.prod n n I‖ ≤ c.b n - c.b m := by
    rw [← dist_eq_norm]
    exact c.heads.tail n n m I le_rfl h
  rw [c.start] at he
  exact ((c.prod n m I - c.p n).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))

/-- The auxiliary norm can use a different chart at each level.
`restrict` costs one on the uncorrected step, and `small` only controls
the single correction. -/
theorem chart_bound (G : ℕ → E →ₗ[ℂ] E)
    (restrict : ∀ m x, ‖G m (c.p m x)‖ ≤ ‖G (m+1) x‖)
    (small : ∀ m I x, ‖G m (c.r m I x)‖ ≤
      (c.b m - c.b (m+1)) / 2 * ‖G (m+1) x‖)
    (n m : ℕ) (I : Idl P) (h : n ≤ m) (x : E) :
    ‖G n (c.prod n m I x)‖ ≤ (1 + (c.b n - c.b m)) * ‖G m (c.p m x)‖ := by
  induction m, h using Nat.le_induction generalizing x with
  | base => simp [c.start]
  | succ m h ih =>
    have ha : 0 ≤ 1 + (c.b n - c.b m) := by linarith only [c.dec h]
    have hb : 1 + (c.b n - c.b m) ≤ 2 := by
      linarith only [c.dec (Nat.zero_le n), c.cap, c.pos m]
    have hd := mul_nonneg (div_nonneg (sub_nonneg.mpr (c.dec (Nat.le_succ m))) (show (0:ℝ) ≤ 2 by norm_num))
        (norm_nonneg (G (m+1) (c.p (m+1) x)))
    rw [← c.absorb n (m+1) I (Nat.le_succ_of_le h) x, c.next n m I h]
    apply (ih _).trans
    rw [map_add, c.idem, c.range]
    have hA := restrict m (c.p (m+1) x)
    have hB := small m I (c.p (m+1) x)
    have hC := norm_add_le (G m (c.p m (c.p (m+1) x)))
      (G m (c.r m I (c.p (m+1) x)))
    rw [map_add]
    refine (mul_le_mul_of_nonneg_left (hC.trans (add_le_add hA hB)) ha).trans ?_
    rw [mul_add]
    linarith only [mul_le_mul_of_nonneg_right hb hd]

/-- The right-hand side uses the physical norm, even if `G m` is badly
conditioned. In each term the change of norm occurs at its correction. -/
theorem mixed (G : ℕ → E →ₗ[ℂ] E)
    (restrict : ∀ m x, ‖G m (c.p m x)‖ ≤ ‖G (m+1) x‖)
    (small : ∀ m I x, ‖G m (c.r m I x)‖ ≤
      (c.b m - c.b (m+1)) / 2 * ‖G (m+1) x‖)
    (cross : ∀ m I x, ‖G m (c.r m I x)‖ ≤ (c.b m - c.b (m+1)) / 2 * ‖x‖)
    (n m : ℕ) (I : Idl P) (h : n ≤ m) (x : E) :
    ‖G n (c.prod n m I x - c.p n x)‖ ≤ (c.b n - c.b m) * ‖x‖ := by
  induction m, h using Nat.le_induction with
  | base => simp [c.start]
  | succ m h ih =>
    have hh : 1 + (c.b n - c.b m) ≤ 2 := by
      linarith only [c.dec (Nat.zero_le n), c.cap, c.pos m]
    have ha := c.chart_bound G restrict small n m I h (c.r m I x)
    rw [c.range] at ha
    have hb := ha.trans (mul_le_mul hh (cross m I x) (norm_nonneg _) (by norm_num))
    rw [c.next n m I h, map_add, c.absorb n m I h, add_sub_right_comm, map_add]
    exact (norm_add_le _ _).trans (by linarith only [ih, hb])

/-- A colour can be chosen before the later ideal. The finite colour
decomposition is used only to find a single projection exceeding the
accumulated correction error. -/
theorem find_colour [CompleteSpace E] (A : ℕ → ℝ)
    (posA : ∀ n, 0 ≤ A n)
    (budget : Tendsto (fun n => (c.traces n).card * A n * c.b n) atTop (𝓝 0))
    (decomp : ∀ n (I : Idl P) x, c.p n x -
      ∑ i ∈ (c.traces n).filter (fun i => I.val i ≠ true), c.test n i (c.p n x) ∈ c.L n I)
    (I : Idl P) (x : E) (hx : x ∉ c.heads.space I) :
    ∃ n i, i ∈ c.traces n ∧ I.val i ≠ true ∧ A n * c.b n * ‖x‖ < ‖c.test n i (c.p n x)‖ := by
  by_contra! hn
  let s := fun n => (c.traces n).filter (fun i => I.val i ≠ true)
  let v := fun n => ∑ i ∈ s n, c.test n i (c.p n x)
  have hv : Tendsto v atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (show Tendsto
      (fun n => (c.traces n).card * A n * c.b n * ‖x‖) atTop (𝓝 0) by
        simpa only [zero_mul] using budget.mul_const ‖x‖)
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ s n, A n * c.b n * ‖x‖ := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hi, hni⟩ := Finset.mem_filter.mp hi
        exact hn n i hi hni
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        have sl : (s n).card ≤ (c.traces n).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sl)
          (mul_nonneg (posA n) (mul_nonneg (c.pos n) (norm_nonneg _)))
  apply hx
  have hlim := (c.trunc x).sub hv
  rw [sub_zero] at hlim
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hlim
  exact Eventually.of_forall fun n => c.heads.toHeads.sub n I (decomp n I x)

/-- One omitted colour works for every later level and every ideal omitting
the same colour. `inv` only controls recovery at a *fixed* head; no uniform
conditioning of the auxiliary charts is required. -/
theorem detect [CompleteSpace E] (A : ℕ → ℝ)
    (posA : ∀ n, 0 ≤ A n)
    (budget : Tendsto (fun n => (c.traces n).card * A n * c.b n) atTop (𝓝 0))
    (decomp : ∀ n (I : Idl P) x, c.p n x -
      ∑ i ∈ (c.traces n).filter (fun i => I.val i ≠ true), c.test n i (c.p n x) ∈ c.L n I)
    (testBound : ∀ n i, i ∈ c.traces n → ∀ x, ‖c.test n i x‖ ≤ A n * ‖x‖)
    (G : ℕ → E →ₗ[ℂ] E)
    (inv : ∀ n, ∃ K : ℝ, 0 < K ∧ ∀ x, ‖x‖ ≤ K * ‖G n x‖)
    (restrict : ∀ m x, ‖G m (c.p m x)‖ ≤ ‖G (m+1) x‖)
    (small : ∀ m I x, ‖G m (c.r m I x)‖ ≤
      (c.b m - c.b (m+1)) / 2 * ‖G (m+1) x‖)
    (I : Idl P) (x : E) (hx : x ∉ c.heads.space I) :
    ∃ i : P, I.val i ≠ true ∧ ∃ a : ℝ, 0 < a ∧ ∀ᶠ m in atTop,
      ∀ J : Idl P, J.val i ≠ true → ∀ y ∈ c.L m J, a ≤ ‖G m (c.p m x - y)‖ := by
  obtain ⟨n,i,hi,hni,margin⟩ := c.find_colour A posA budget decomp I x hx
  obtain ⟨K,hK,hKi⟩ := inv n
  let δ := ‖c.test n i (c.p n x)‖ - A n * c.b n * ‖x‖
  have hδ : 0 < δ := sub_pos.mpr margin
  have ha : 0 < A n + 1 := add_pos_of_nonneg_of_pos (posA _) zero_lt_one
  have hb : 0 < (A n + 1) * (K * 2) := by positivity
  refine ⟨i,hni,δ / ((A n + 1) * (K * 2)),div_pos hδ hb,?_⟩
  filter_upwards [eventually_ge_atTop n] with m h
  intro J hj y hy
  have hd := (c.bound_apply n m J h x).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (c.pos m)) (norm_nonneg _))
  have hl := (testBound n i hi _).trans (mul_le_mul_of_nonneg_left hd (posA n))
  rw [map_sub] at hl
  have h₁ : δ ≤ ‖c.test n i (c.prod n m J x)‖ := by
    have hh := norm_sub_norm_le (c.test n i (c.p n x)) (c.test n i (c.prod n m J x))
    rw [norm_sub_rev] at hh
    unfold δ
    linarith only [hl, hh]
  let z := c.p m x - y
  have h₂ : c.test n i (c.prod n m J z) = c.test n i (c.prod n m J x) := by
    unfold z
    rw [map_sub, c.absorb n m J h, map_sub, c.miss n i J hj _ (c.maps n m J h y hy),
      sub_zero]
  have h₃ := c.chart_bound G restrict small n m J h z
  have hz : c.p m z = z := by
    unfold z
    rw [map_sub, c.idem, c.support m J y hy]
  rw [hz] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_right
    (show 1 + (c.b n - c.b m) ≤ 2 by
      linarith only [c.dec (Nat.zero_le n), c.cap, c.pos m]) (norm_nonneg _))
  apply (div_le_iff₀ hb).mpr
  rw [← h₂] at h₁
  refine h₁.trans ((testBound n i hi _).trans ?_)
  rw [mul_comm ‖G m _‖,mul_assoc (A n + 1), mul_assoc K]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
    ((hKi _).trans (mul_le_mul_of_nonneg_left h₄ hK.le)) (norm_nonneg _) ha.le

/-- Losses need only have a small tail relative to the scale at its start.
No convergence rate for that scale or for individual trajectories is used. -/
theorem normalized {J : Type} (s : ℕ → J → ℝ) (C loss tail : ℕ → ℝ)
    (hC : ∀ n, 0 < C n) (hl : ∀ n, 0 ≤ loss n)
    (ht : Tendsto tail atTop (𝓝 0))
    (cost : ∀ n m, n ≤ m → ∑ j ∈ Finset.Ico n m, loss j ≤ tail n / C n)
    (a : ℝ) (ha : 0 < a)
    (start : ∀ᶠ n in atTop, ∀ i, a / C n ≤ s n i)
    (step : ∀ m i, s m i - loss m ≤ (1 + (c.b m - c.b (m+1))) * s (m+1) i) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ m in atTop, ∀ i, θ ≤ s m i := by
  obtain ⟨n, hn, hb, he⟩ := (start.and ((c.vanish.eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / 4 by norm_num))).and
      (ht.eventually (gt_mem_nhds (div_pos ha (show (0:ℝ) < 4 by norm_num)))))).exists
  change c.b n < 1 / 4 at hb
  change tail n < a / 4 at he
  have hA := div_pos ha (hC n)
  refine ⟨a / C n / 2, half_pos hA, ?_⟩
  filter_upwards [eventually_ge_atTop n] with m hm
  intro i
  have recBound : (1 - (c.b n - c.b m)) * (a / C n) -
      ∑ j ∈ Finset.Ico n m, loss j ≤ s m i := by
    induction m, hm using Nat.le_induction with
    | base => simpa using hn i
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm]
      have ls := Finset.sum_nonneg (s := Finset.Ico n m) (fun j _ => hl j)
      have dn := mul_nonneg (sub_nonneg.mpr (c.dec hm)) hA.le
      have dd := sub_nonneg.mpr (c.dec (Nat.le_succ m))
      rcases le_total (s (m+1) i) (a / C n) with h | h
      · linarith only [ih, step m i, mul_le_mul_of_nonneg_left h dd]
      · linarith only [h, dn, mul_nonneg dd hA.le, ls, hl m]
  have htail := (cost n m hm).trans
    (div_le_div_of_nonneg_right he.le (hC n).le)
  rw [div_right_comm] at htail
  linarith only [recBound, htail, mul_le_mul_of_nonneg_right hb.le hA.le,
    mul_nonneg (c.pos m) hA.le]

#print axioms pos
#print axioms start
#print axioms next
#print axioms absorb
#print axioms increment
#print axioms telescoping
#print axioms bound
#print axioms step
#print axioms finite
#print axioms increasing
#print axioms fixes
#print axioms maps
#print axioms bound_apply
#print axioms chart_bound
#print axioms mixed
#print axioms find_colour
#print axioms detect
#print axioms normalized
end Cuts

namespace Column
open Finset

/-- Each relation in (4) has a finite list `colour 0, ..., colour (r-1)`.
Only *internal* coordinates have readers. The last coordinate, carrying
the small factor in the relation, is never divided by it. -/
def missing (r : ℕ) (colour : ℕ → P) (I : Idl P) : Finset ℕ :=
  (range r).filter (fun j => I.val (colour j) ≠ true)

def cut (r : ℕ) (colour : ℕ → P) (I : Idl P) : ℕ :=
  if h : (missing r colour I).Nonempty then (missing r colour I).min' h else 0

theorem cut_spec (r : ℕ) (colour : ℕ → P) (I : Idl P) :
    (cut r colour I < r ∧ I.val (colour (cut r colour I)) ≠ true) ∨
    (cut r colour I = 0 ∧ ∀ j < r, I.val (colour j) = true) := by
  by_cases h : (missing r colour I).Nonempty
  · left
    rw [cut, dif_pos h]
    obtain ⟨hj,hc⟩ := mem_filter.mp ((missing r colour I).min'_mem h)
    exact ⟨mem_range.mp hj,hc⟩
  · right
    refine ⟨dif_neg h,fun j hj => ?_⟩
    by_contra hn
    exact h ⟨j,mem_filter.mpr ⟨mem_range.mpr hj, hn⟩⟩

def correction (r : ℕ) (colour : ℕ → P) (D : ℕ → E →L[ℂ] E) (I : Idl P) :
    E →L[ℂ] E := -∑ j ∈ range (cut r colour I), D j

theorem localTrace (r : ℕ) (colour : ℕ → P) (D : ℕ → E →L[ℂ] E) (I J : Idl P)
    (eq : ∀ j < r, I.val (colour j) = J.val (colour j)) :
    correction r colour D I = correction r colour D J := by
  have miss : missing r colour I = missing r colour J :=
    filter_congr fun j hj => by rw [eq j (mem_range.mp hj)]
  simp only [correction, cut, miss]

theorem bound (r : ℕ) (colour : ℕ → P) (D : ℕ → E →L[ℂ] E) (I : Idl P) :
    ‖correction r colour D I‖ ≤ ∑ j ∈ range (r-1), ‖D j‖ := by
  rw [correction,norm_neg]
  have h : cut r colour I ≤ r - 1 := by
    rcases cut_spec r colour I with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  apply (norm_sum_le _ _).trans
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => norm_nonneg _)

/-- `u j` is the old contribution of the coefficient vector in column j.
For internal blocks the reader sees `u j - u (j+1)`. The estimate works for
the singleton case too, where no difference coordinate exists. -/
theorem cancel (r : ℕ) (colour : ℕ → P) (D : ℕ → E →L[ℂ] E) (I : Idl P)
    (x : E) (u : ℕ → E) (L : Submodule ℂ E)
    (diff : ∀ j, j+1 < r → D j x = u j - u (j+1))
    (absent : ∀ j < r, I.val (colour j) ≠ true → u j = 0)
    (all : (∀ j < r, I.val (colour j) = true) → u 0 ∈ L) :
    u 0 + correction r colour D I x ∈ L := by
  rw [correction, ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply]
  rcases cut_spec r colour I with ⟨h,h'⟩ | ⟨h,h'⟩
  · have hs : ∑ j ∈ range (cut r colour I), D j x = u 0 - u (cut r colour I) := by
      rw [← sum_range_sub' u]
      exact sum_congr rfl (fun j hj => diff j (lt_of_le_of_lt (Nat.succ_le_of_lt
        (mem_range.mp hj)) h))
    rw [hs, absent _ h h', sub_zero, add_neg_cancel]
    exact L.zero_mem
  · rw [h, sum_range_zero, neg_zero,add_zero]
    exact all h'

variable {F : Type} [Fintype F] (r : F → ℕ) (colour : F → ℕ → P)
  (D : F → ℕ → E →L[ℂ] E)

def total (I : Idl P) : E →L[ℂ] E :=
  ∑ t, correction (r t) (colour t) (D t) I

/-- Assemble the local operator budget, the finite-trace property and both
support rules needed by `Cuts`. `p` and `q` truncate at adjacent levels.
The rows `D t j` are the composed readers of the internal coordinates. -/
theorem estimates (p q : E →L[ℂ] E) (s : Finset P)
    (labels : ∀ t j, j < r t → colour t j ∈ s)
    (read : ∀ t j x, D t j (q x) = D t j x)
    (range : ∀ t j x, p (D t j x) = D t j x)
    (skip : ∀ t j x, D t j (p x) = 0)
    (I : Idl P) :
    ‖total r colour D I‖ ≤ ∑ t, ∑ j ∈ Finset.range (r t - 1), ‖D t j‖ ∧
    (∀ J : Idl P, (∀ i ∈ s, I.val i = J.val i) → total r colour D I = total r colour D J) ∧
    (∀ x, total r colour D I (q x) = total r colour D I x) ∧
    (∀ x, p (total r colour D I x) = total r colour D I x) ∧
    ∀ x, total r colour D I (p x) = 0 := by
  unfold total
  refine ⟨(norm_sum_le _ _).trans (sum_le_sum fun t _ => bound _ _ _ _), ?_, ?_, ?_, ?_⟩
  · intro J he
    exact sum_congr rfl fun t _ => localTrace _ _ _ _ _ (fun j hj => he _ (labels t j hj))
  · intro x
    simp only [correction,ContinuousLinearMap.sum_apply,ContinuousLinearMap.neg_apply,read]
  · intro x
    simp only [correction,ContinuousLinearMap.sum_apply,ContinuousLinearMap.neg_apply,
      map_sum,map_neg,range]
  · intro x
    simp only [correction,ContinuousLinearMap.sum_apply,ContinuousLinearMap.neg_apply,
      skip,sum_const_zero,neg_zero]

/-- The remaining single-level obligation `Cuts.retreat`, with arbitrarily
many relation blocks and an ordinary old part. There is no restriction on
how often a colour may occur across the different blocks. -/
theorem retreat (p : E →L[ℂ] E) (I : Idl P) (L : Submodule ℂ E)
    (x y : E) (u : F → ℕ → E)
    (old : y ∈ L) (parts : p x = y + ∑ t, u t 0)
    (diff : ∀ t j, j+1 < r t → D t j x = u t j - u t (j+1))
    (absent : ∀ t j, j < r t → I.val (colour t j) ≠ true → u t j = 0)
    (all : ∀ t, (∀ j < r t, I.val (colour t j) = true) → u t 0 ∈ L) :
    p x + total r colour D I x ∈ L := by
  rw [parts, total, ContinuousLinearMap.sum_apply, add_assoc, ← sum_add_distrib]
  exact L.add_mem old (L.sum_mem fun t _ =>
    cancel _ _ _ _ _ _ _ (diff t) (absent t) (all t))

#print axioms cut_spec
#print axioms localTrace
#print axioms bound
#print axioms cancel
#print axioms estimates
#print axioms retreat
end Column
end OrbitClosed
