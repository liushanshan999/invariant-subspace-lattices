import JoinExtension
import JoinSlots
import JoinMultipliers
import JoinHomogeneous
import JoinLimit
import JoinInterpolation

set_option autoImplicit false
noncomputable section
namespace JoinCycle
open JoinSlots JoinHomogeneous JoinExtension Module
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {n d : ℕ}

/-- Once the first k factors have acted, exactly the needed prefix is zero. -/
theorem prefix_zero (T : E →L[ℂ] E) (u : Fin (n+1) → ℂ) (τ : ℂ) (v : Slots E n)
    (k : ℕ) (i : Fin (n+1)) (hi : i.val < k) :
    (ordered (X n T) (Y T u τ) (extend u) k) v i = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    let w := (ordered (X n T) (Y T u τ) (extend u) k) v
    rw [ordered, ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      PiLp.sub_apply, ContinuousLinearMap.smul_apply, PiLp.smul_apply, x_apply]
    change Y T u τ w i - extend u k • T (w i) = 0
    have shift_off : Y T u τ w i = u i • T (w i) := by
      cases i using Fin.cases with
      | zero => exact y_zero T u τ w
      | succ j =>
        rw [y_succ, show w j.castSucc = 0 from ih _ (Nat.lt_of_succ_lt_succ hi), smul_zero, add_zero]
    rw [shift_off]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
    · rw [show w i = 0 from ih _ h, map_zero, smul_zero, smul_zero, sub_self]
    · subst k
      rw [extend, dif_pos i.isLt, sub_self]

theorem clear_slots (T : E →L[ℂ] E) (u : Fin (n+1) → ℂ) (τ : ℂ) :
    ordered (X n T) (Y T u τ) (extend u) (n+1) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  exact PiLp.ext fun i => prefix_zero T u τ v _ i i.isLt

theorem y_nil (T : E →L[ℂ] E) (u : Fin (n+1) → ℂ) (τ : ℂ) (ht : T^d = 0)
    (hc : ∀ k : ℕ, 0 < k → k < d → (∏ i, (1 - Polynomial.C (u i) * Polynomial.X)).coeff k = 0) :
    (Y T u τ)^(n+1) = 0 :=
  nilpotent _ _ u (commute T u τ) (x_nil n T ht) hc (clear_slots T u τ)

variable [FiniteDimensional ℂ E]

theorem slots_dim (n : ℕ) (hdim : finrank ℂ E = d) : finrank ℂ (Slots E n) = d*(n+1) := by
  rw [(WithLp.linearEquiv 2 ℂ (Fin (n+1) → E)).finrank_eq, finrank_pi_fintype]
  simp [hdim, Nat.mul_comm]

/-- The rectangular basis, without any basis or Jordan-form input. -/
def rectangle (T : E →L[ℂ] E) (u : Fin (n+1) → ℂ) (τ : ℂ) (b : E)
    (hdim : finrank ℂ E = d) (hd : 0 < d) (ht : T^d = 0) (hb : (T^(d-1)) b ≠ 0)
    (hτ : τ ≠ 0)
    (hc : ∀ k : ℕ, 0 < k → k < d → (∏ i, (1 - Polynomial.C (u i) * Polynomial.X)).coeff k = 0) :
    Rect (Slots E n) d (n+1) where
  X := X n T
  Y := Y T u τ
  b := first n b
  hd := hd
  hD := Nat.succ_pos n
  dim := slots_dim n hdim
  comm := commute T u τ
  xnil := x_nil n T ht
  ynil := y_nil T u τ ht hc
  corner := corner T u τ b hτ hb

section Test
open JoinLimit.Chain

omit [FiniteDimensional ℂ E] in
theorem reach_last (T : E →L[ℂ] E) (u : Fin (n+1) → ℂ) (τ ε : ℂ) (b : E)
    (W : Slots E n →L[ℂ] Slots E n) (hd : 0 < d) (ht : T^d = 0)
    (line : Line W ⊤) (nil : W^(d*(n+1)) = 0) (long : (W^(d*(n+1)-1)) (first n b) ≠ 0)
    (rounds : ∀ v, (W^(d*d)) v = ε^d • (Y T u τ ^ d) v)
    {B : ℕ} (len : 2*(d*d)+B ≤ d*(n+1)) (x : Slots E n) (hx : x 0 ≠ 0) (z : E) :
    Reaches W ((W^B) x) (last n z) := by
  refine reach (b := first n b) line (fun _ _ => Submodule.mem_top) Submodule.mem_top
    Submodule.mem_top Submodule.mem_top (Nat.mul_pos hd hd) len
    (fun v _ => by rw [nil, ContinuousLinearMap.zero_apply]) long ?_ ?_
  · intro v _ hv
    apply hx
    rw [← hv, rounds, PiLp.smul_apply, y_first T u τ ht, smul_zero]
  · rw [rounds, y_last T u τ ht, smul_zero]
end Test

omit [FiniteDimensional ℂ E] in
theorem endpoints (T : E →L[ℂ] E) (a : Fin (n+1) → ℂ) {l r : ℂ} {τ : ℝ}
    (hl : ‖l‖ ≤ 1) (hr : ‖r‖ ≤ 1) (hτ : 0 < τ) (ht : ‖T‖ + τ < 1)
    (left : a 0 = l) (right : a (Fin.last n) = r)
    (small : ∀ i, i ≠ 0 → i ≠ Fin.last n → ‖a i‖ ≤ τ) :
    ‖Y T a τ‖ ≤ ‖T‖ + τ ∧ ‖diag T (mask n l r)‖ ≤ ‖T‖ ∧
      ‖Y T a τ - diag T (mask n l r)‖ ≤ 2*τ := by
  have ht' := norm_nonneg T
  have hτ' : ‖(τ:ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
  have all : ∀ i, ‖a i‖ ≤ 1 := by
    intro i
    by_cases hi : i = 0
    · rw [hi, left]; exact hl
    by_cases hj : i = Fin.last n
    · rw [hj, right]; exact hr
    exact (small i hi hj).trans (by linarith)
  have eq : ends a = mask n l r := by
    funext i
    by_cases hi : i = 0
    · simp [hi, ends, mask, left]
    by_cases hj : i = Fin.last n
    · simp [ends, mask, hj, right, show Fin.last n ≠ 0 by rwa [← hj]]
    simp [ends, mask, hi, hj]
  rw [← eq]
  refine ⟨by simpa only [hτ'] using norm_y T a τ all, ?_, ?_⟩
  · have h : ∀ i, ‖ends a i‖ ≤ 1 := by
      intro i
      rw [ends]
      split
      · exact all i
      · simp
    simpa only [one_mul] using norm_diag T (ends a) zero_le_one h
  · have he := norm_y_sub T a (τ:ℂ) (by linarith) (fun i hi hj => hτ'.symm ▸ small i hi hj)
    rwa [hτ'] at he

/-- All statements about a single W refer to the very same operator. -/
structure Block (T : E →L[ℂ] E) (b : E) (d n : ℕ) (l r : ℂ) (τ : ℝ)
    (Y₀ : Slots E n →L[ℂ] Slots E n) (ε : ℂ) (W : Slots E n →L[ℂ] Slots E n) : Prop where
  cycle : W^d = ε • Y₀
  close : ‖W - X n T‖ < τ
  strict : ‖W‖ < 1
  ynorm : ‖Y₀‖ ≤ ‖T‖ + τ
  znorm : ‖diag T (mask n l r)‖ ≤ ‖T‖
  near : ‖Y₀ - diag T (mask n l r)‖ ≤ 2*τ
  nil : W^(d*(n+1)) = 0
  long : (W^(d*(n+1)-1)) (first n b) ≠ 0
  line : JoinLimit.Chain.Line W ⊤
  first_off : ∀ v, (W^(d*d)) v 0 = 0
  last_off : ∀ z, (W^(d*d)) (last n z) = 0
  reach : ∀ B : ℕ, 2*(d*d)+B ≤ d*(n+1) → ∀ x : Slots E n, x 0 ≠ 0 →
    ∀ z : E, JoinLimit.Chain.Reaches W ((W^B) x) (last n z)

/-- One may choose the slot count jointly across colours, and afterwards
    choose a common nonzero epsilon as small as needed. -/
theorem exists_block (T : E →L[ℂ] E) (b : E) (hdim : finrank ℂ E = d)
    (hd : 0 < d) (ht : T^d = 0) (hb : (T^(d-1)) b ≠ 0) (l r : ℂ)
    (hl : ‖l‖ ≤ 1) (hr : ‖r‖ ≤ 1) {τ : ℝ} (hτ : 0 < τ) (gap : ‖T‖ + τ < 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ Y₀ : Slots E n →L[ℂ] Slots E n, ∃ η : ℝ, 0 < η ∧
      ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ ≤ η → ∃ W, Block T b d n l r τ Y₀ ε W := by
  obtain ⟨N,hN⟩ := JoinMultipliers.exists_multipliers l r d hτ
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨u,hu,hv,small,hc⟩ := hN n hn
  obtain ⟨hy,hz,hnear⟩ := endpoints T u hl hr hτ gap hu hv small
  have htau : (τ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  let a := rectangle T u (τ:ℂ) b hdim hd ht hb htau hc
  obtain ⟨η,hη,hclose⟩ := a.close hτ
  refine ⟨Y T u τ, η, hη, fun ε hε hsmall => ?_⟩
  let W := a.turn ε
  have hw : ‖W - X n T‖ < τ := hclose ε hsmall
  have strict : ‖W‖ < 1 := by
    have h := norm_add_le (W-X n T) (X n T)
    rw [sub_add_cancel] at h
    linarith only [h, hw, norm_x n T, gap]
  have long : (W^(d*(n+1)-1)) (first n b) ≠ 0 := a.long hε
  have line : JoinLimit.Chain.Line W ⊤ := fun _ _ hx he _ _ hy' => a.line hε hx he hy'
  have rounds : ∀ v, (W^(d*d)) v = ε^d • (Y T u τ ^ d) v := a.rounds ε d
  refine ⟨W, a.cycle ε, hw, strict, hy, hz, hnear, a.nil ε, long, line, ?_, ?_, ?_⟩
  · intro v
    rw [rounds, PiLp.smul_apply, y_first T u τ ht, smul_zero]
  · intro z
    rw [rounds, y_last T u τ ht, smul_zero]
  · exact fun _ => reach_last T u τ ε b W hd ht line (a.nil ε) long rounds

section Family
variable {ι : Type} [Fintype ι] [Nonempty ι]
variable {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
  [∀ i, FiniteDimensional ℂ (F i)]

/-- Colours need neither agree as spaces nor be represented in a common orthogonal basis. -/
theorem simultaneous (T : ∀ i, F i →L[ℂ] F i) (b : ∀ i, F i) (hd : 0 < d)
    (hdim : ∀ i, finrank ℂ (F i) = d) (ht : ∀ i, T i ^ d = 0)
    (hb : ∀ i, (T i ^ (d-1)) (b i) ≠ 0) (l r : ι → ℂ)
    (hl : ∀ i, ‖l i‖ ≤ 1) (hr : ∀ i, ‖r i‖ ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (gap : ∀ i, ‖T i‖ + τ < 1) (B : ℕ) :
    ∃ n : ℕ, 0 < n ∧ 2*(d*d)+B ≤ d*(n+1) ∧ ∃ ε : ℝ, 0 < ε ∧
      ∃ Y₀ W : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n,
        ∀ i, Block (T i) (b i) d n (l i) (r i) τ (Y₀ i) ε (W i) := by
  classical
  choose N hN using fun i => exists_block (T i) (b i) (hdim i) hd (ht i) (hb i)
    (l i) (r i) (hl i) (hr i) hτ (gap i)
  let n := Finset.univ.sup N + (2*(d*d)+B) + 1
  have hn : ∀ i, N i ≤ n := by
    intro i
    exact (Finset.le_sup (f := N) (Finset.mem_univ i)).trans (by unfold n; omega)
  have len : 2*(d*d)+B ≤ d*(n+1) := by
    have h : n+1 ≤ d*(n+1) := by simpa using Nat.mul_le_mul_right (n+1) hd
    exact le_trans (by unfold n; omega) h
  choose Y₀ η hη hW using fun i => hN i n (hn i)
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ η Finset.univ_nonempty
  have he : (η j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hη j).ne'
  have small : ∀ i, ‖(η j : ℂ)‖ ≤ η i := by
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hη j)]
    exact hj _ (Finset.mem_univ i)
  choose W hw using fun i => hW i (η j) he (small i)
  exact ⟨n,Nat.succ_pos _,len,η j,hη j,Y₀,W,hw⟩
end Family

#print axioms prefix_zero
#print axioms clear_slots
#print axioms y_nil
#print axioms slots_dim
#print axioms reach_last
#print axioms endpoints
#print axioms exists_block
#print axioms simultaneous
end JoinCycle
