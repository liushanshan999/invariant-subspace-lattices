import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/- Apostol--Salinas, Problem 1. All coordinates in this file start at zero. -/
noncomputable section
namespace NilpotentRates
open Filter Topology
abbrev H := ℓ²(ℕ, ℂ)
abbrev Op := H →L[ℂ] H

local instance : Nontrivial H := by
  let x : H := lp.single 2 0 1
  refine ⟨x, 0, fun h => ?_⟩
  have a := congrArg (fun v : H => v 0) h
  simp [x] at a

private theorem hs (x : H) : HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (p := 2) (by norm_num) x

private theorem mem {f : ℕ → ℂ} (h : Summable (fun i => ‖f i‖ ^ 2)) :
    Memℓp (E := fun _ : ℕ => ℂ) f 2 := by
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private theorem mono {x y : H} (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : ‖x‖ ≤ ‖y‖ := by
  have aux := (hs x).summable.tsum_le_tsum
    (g := fun i => ‖y i‖ ^ 2) (fun i => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
    (hs y).summable
  rw [(hs x).tsum_eq, (hs y).tsum_eq] at aux
  nlinarith [norm_nonneg x, norm_nonneg y]

def part (p : ℕ → Prop) [DecidablePred p] (x : H) : H :=
  ⟨fun i => if p i then x i else 0, mem (Summable.of_nonneg_of_le
    (fun i => sq_nonneg _) (fun i => by split <;> simp) (hs x).summable)⟩

abbrev front (m : ℕ) := part (fun i => i ≤ m)
abbrev back (m : ℕ) := part (fun i => m < i)

private theorem part_apply (p : ℕ → Prop) [DecidablePred p] (x : H) (i : ℕ) :
    part p x i = if p i then x i else 0 := rfl

private theorem part_le (p : ℕ → Prop) [DecidablePred p] (x : H) : ‖part p x‖ ≤ ‖x‖ := by
  apply mono
  intro i
  rw [part_apply]
  split <;> simp

private theorem part_sub (p : ℕ → Prop) [DecidablePred p] (x y : H) :
    part p (x-y) = part p x - part p y := by
  apply lp.ext
  funext i
  simp only [lp.coeFn_sub, Pi.sub_apply, part_apply]
  split <;> simp

private theorem split_sum (m : ℕ) (x : H) : front m x + back m x = x := by
  apply lp.ext
  funext i
  simp only [front, back, lp.coeFn_add, Pi.add_apply, part_apply]
  by_cases h : i ≤ m
  · simp [h, not_lt_of_ge h]
  · simp [h, lt_of_not_ge h]

private def seqW (x : H) : ℕ → ℂ
  | 0 => 0
  | i+1 => ((1 / (i+1:ℝ) : ℝ) : ℂ) * x i

private theorem seq_norm (x : H) (i : ℕ) :
    ‖seqW x (i+1)‖ = 1 / (i+1:ℝ) * ‖x i‖ := by
  rw [seqW, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 1 / (i+1:ℝ))]

private theorem seq_le (x : H) (i : ℕ) : ‖seqW x (i+1)‖ ≤ ‖x i‖ := by
  rw [seq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by simp : (1:ℝ) ≤ i+1) |>.trans (by norm_num))

private def linW : H →ₗ[ℂ] H where
  toFun x := ⟨seqW x, mem (by
    apply (summable_nat_add_iff 1).mp
    exact Summable.of_nonneg_of_le (fun i => sq_nonneg _)
      (fun i => pow_le_pow_left₀ (norm_nonneg _) (seq_le x i) 2) (hs x).summable)⟩
  map_add' x y := by
    apply lp.ext
    funext i
    change seqW (x+y) i = seqW x i + seqW y i
    cases i <;> simp [seqW, mul_add]
  map_smul' c x := by
    apply lp.ext
    funext i
    change seqW (c • x) i = c * seqW x i
    cases i <;> simp [seqW, lp.coeFn_smul, mul_left_comm]

private theorem shift_sum (y : H) (h : y 0 = 0) :
    HasSum (fun i => ‖y (i+1)‖ ^ 2) (‖y‖ ^ 2) := by
  simpa [h] using (hasSum_nat_add_iff' 1).mpr (hs y)

private theorem upper {x y : H} {c : ℝ} (hc : 0 ≤ c) (h0 : y 0 = 0)
    (h : ∀ i, ‖y (i+1)‖ ≤ c * ‖x i‖) : ‖y‖ ≤ c * ‖x‖ := by
  have u := shift_sum y h0
  have v := (hs x).mul_left (c^2)
  have aux := u.summable.tsum_le_tsum (g := fun i => c^2 * ‖x i‖^2)
    (fun i => by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h i) 2) v.summable
  rw [u.tsum_eq, v.tsum_eq, ← mul_pow] at aux
  nlinarith [norm_nonneg y, mul_nonneg hc (norm_nonneg x)]

def W : Op := linW.mkContinuous 1 (fun x =>
  upper (x := x) (y := linW x) (by norm_num : (0:ℝ) ≤ 1) rfl
    (fun i => by rw [one_mul]; exact seq_le x i))

theorem W_zero (x : H) : W x 0 = 0 := rfl
theorem W_norm (x : H) (i : ℕ) : ‖W x (i+1)‖ = 1 / (i+1:ℝ) * ‖x i‖ := seq_norm x i

def wt (m : ℕ) : ℝ := 1 / (m+1:ℝ)

theorem wt_pos (m : ℕ) : 0 < wt m := by unfold wt; positivity
theorem wt_anti {i j : ℕ} (h : i ≤ j) : wt j ≤ wt i :=
  one_div_le_one_div_of_le (by positivity) (by gcongr)

private theorem lower {x y : H} {c : ℝ} (h0 : y 0 = 0)
    (h : ∀ i, c * ‖x i‖ ≤ ‖y (i+1)‖) (hc : 0 ≤ c) : c * ‖x‖ ≤ ‖y‖ := by
  have u := shift_sum y h0
  have v := (hs x).mul_left (c^2)
  have aux := v.summable.tsum_le_tsum (g := fun i => ‖y (i+1)‖^2)
    (fun i => by simpa only [mul_pow] using
      pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg _)) (h i) 2) u.summable
  rw [v.tsum_eq, u.tsum_eq, ← mul_pow] at aux
  nlinarith [norm_nonneg y, mul_nonneg hc (norm_nonneg x)]

theorem front_est {m : ℕ} {x : H} (hx : x m = 0) :
    wt m * ‖front m x‖ ≤ ‖front m (W x)‖ := by
  apply lower _ _ (wt_pos m).le
  · simp [front, part_apply, W_zero]
  intro i
  simp only [front, part_apply]
  rcases lt_trichotomy i m with hi | rfl | hi
  · rw [if_pos hi.le, if_pos (by omega : i+1 ≤ m), W_norm]
    exact mul_le_mul_of_nonneg_right (wt_anti hi.le) (norm_nonneg _)
  · simp [hx]
  · simp [not_le.mpr hi]

theorem back_est {m : ℕ} {x : H} (hx : x m = 0) :
    ‖back m (W x)‖ ≤ wt (m+1) * ‖back m x‖ := by
  apply upper (wt_pos _).le
  · simp [back, part_apply]
  intro i
  simp only [back, part_apply]
  rcases lt_trichotomy i m with hi | rfl | hi
  · simp [not_lt.mpr (show i+1 ≤ m by omega), not_lt.mpr hi.le]
  · simp [W_norm, hx]
  · rw [if_pos hi, if_pos (by omega : m < i+1), W_norm]
    exact mul_le_mul_of_nonneg_right (wt_anti hi) (norm_nonneg _)

def Cone (m : ℕ) (x : H) : Prop := ‖back m x‖ < ‖front m x‖

theorem cone_step {N : Op} {m : ℕ} {x : H} (hx : x m = 0) (hc : Cone m x)
    (hd : 4 * ‖N-W‖ < wt m - wt (m+1)) : Cone m (N x) := by
  unfold Cone at *
  have pos : 0 < ‖front m x‖ := lt_of_le_of_lt (norm_nonneg _) hc
  have normx : ‖x‖ ≤ 2 * ‖front m x‖ := by
    have tr := norm_add_le (front m x) (back m x)
    rw [split_sum] at tr
    linarith
  have error : ‖N x - W x‖ ≤ ‖N-W‖ * (2 * ‖front m x‖) :=
    ((N-W).le_opNorm x).trans (mul_le_mul_of_nonneg_left normx (norm_nonneg _))
  have est (p : ℕ → Prop) [DecidablePred p] :
      |‖part p (N x)‖ - ‖part p (W x)‖| ≤ ‖N-W‖ * (2 * ‖front m x‖) := by
    apply (abs_norm_sub_norm_le _ _).trans
    rw [← part_sub]
    exact (part_le _ _).trans error
  have a := (abs_le.mp (est (fun i => i ≤ m))).1
  have b := (abs_le.mp (est (fun i => m < i))).2
  have c := (back_est hx).trans (mul_le_mul_of_nonneg_left hc.le (wt_pos _).le)
  have u := mul_lt_mul_of_pos_right hd pos
  unfold front back at *
  have h := front_est hx
  unfold front at h
  linarith

private def pack (m : ℕ) : (Fin (m+1) → ℂ) →ₗ[ℂ] H where
  toFun z := ⟨fun i => if h : i < m+1 then z ⟨i,h⟩ else 0, mem (by
    apply summable_of_ne_finset_zero (s := Finset.range (m+1))
    intro i hi
    simp [show ¬ i < m+1 by simpa using hi])⟩
  map_add' z u := by
    apply lp.ext
    funext i
    change (if h : i < m+1 then (z+u) ⟨i,h⟩ else 0) =
      (if h : i < m+1 then z ⟨i,h⟩ else 0) + (if h : i < m+1 then u ⟨i,h⟩ else 0)
    split <;> simp
  map_smul' c z := by
    apply lp.ext
    funext i
    change (if h : i < m+1 then (c • z) ⟨i,h⟩ else 0) =
      c * (if h : i < m+1 then z ⟨i,h⟩ else 0)
    split <;> simp

private theorem pack_apply {m : ℕ} (z : Fin (m+1) → ℂ) (i : ℕ) :
    pack m z i = if h : i < m+1 then z ⟨i,h⟩ else 0 := rfl

private def conditions (N : Op) (m : ℕ) : (Fin (m+1) → ℂ) →ₗ[ℂ] (Fin m → ℂ) where
  toFun z k := (N ^ (k:ℕ)) (pack m z) m
  map_add' z u := by funext k; simp
  map_smul' c z := by funext k; simp [lp.coeFn_smul]

theorem find_vector (N : Op) (m : ℕ) :
    ∃ x : H, Cone m x ∧ ∀ k < m, ((N^k) x) m = 0 := by
  have hk : LinearMap.ker (conditions N m) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [Module.finrank_fintype_fun_eq_card]
  obtain ⟨z, hz, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have h0 : pack m z ≠ 0 := by
    intro he
    apply hn
    funext i
    have hi := congrArg (fun v : H => v i.val) he
    simpa [pack_apply, i.isLt] using hi
  have hf : front m (pack m z) = pack m z := by
    apply lp.ext
    funext i
    by_cases hi : i ≤ m
    · simp [front, part_apply, hi]
    · simp [front, part_apply, hi, pack_apply, show ¬ i < m+1 by omega]
  have hb : back m (pack m z) = 0 := by
    have h := split_sum m (pack m z)
    rw [hf] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  refine ⟨pack m z, ?_, ?_⟩
  · unfold Cone
    rw [hf, hb, norm_zero]
    exact norm_pos_iff.mpr h0
  intro k h
  exact congrFun (LinearMap.mem_ker.mp hz) (⟨k,h⟩ : Fin m)

theorem gap_bound (N : Op) (m : ℕ) (hn : N^m = 0) :
    wt m - wt (m+1) ≤ 4 * ‖N-W‖ := by
  by_contra! small
  obtain ⟨x, hx, he⟩ := find_vector N m
  have stays : ∀ k ≤ m, Cone m ((N^k) x) := by
    intro k
    induction k with
    | zero => intro; simpa using hx
    | succ k ih =>
      intro hk
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      exact cone_step (he k hk) (ih (by omega)) small
  have h := stays m le_rfl
  rw [hn, ContinuousLinearMap.zero_apply] at h
  exact (not_lt_of_ge ((part_le _ (0:H)).trans
    (by rw [norm_zero]; exact norm_nonneg (back m 0)))) h

theorem zeros (k : ℕ) (x : H) : ∀ i < k, (W^k) x i = 0 := by
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro i hi
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    cases i with
    | zero => exact W_zero _
    | succ i =>
      rw [← norm_eq_zero, W_norm, ih i (by omega), norm_zero, mul_zero]

theorem tail_power (m k : ℕ) : ‖W^(m+k)‖ ≤ wt m ^ k * ‖W^m‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ' W, pow_succ' (wt m), mul_assoc]
    refine (W * W^(m+k)).opNorm_le_bound (M := wt m * (wt m^k * ‖W^m‖))
      (mul_nonneg (wt_pos m).le (mul_nonneg (pow_nonneg (wt_pos m).le _) (norm_nonneg _))) ?_
    intro x
    rw [ContinuousLinearMap.mul_apply, mul_assoc]
    apply le_trans (b := wt m * ‖(W^(m+k)) x‖)
    · apply upper (wt_pos m).le (W_zero _)
      intro i
      rw [W_norm]
      by_cases h : m ≤ i
      · exact mul_le_mul_of_nonneg_right (wt_anti h) (norm_nonneg _)
      · rw [zeros (m+k) x i (by omega), norm_zero, mul_zero, mul_zero]
    exact mul_le_mul_of_nonneg_left
      (((W^(m+k)).le_opNorm x).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _)))
      (wt_pos _).le

theorem quasi : spectralRadius ℂ W = 0 := by
  apply le_antisymm _ bot_le
  unfold spectralRadius
  refine iSup_le (fun z => iSup_le (fun hz => ?_))
  suffices z = 0 by simp [this]
  by_contra h
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr h
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hp
  change wt m < ‖z‖ at hm
  have hw := wt_pos m
  have hgt : 1 < ‖z‖ / wt m := (one_lt_div hw).mpr hm
  obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hgt).eventually
    (eventually_gt_atTop (‖W^m‖ / ‖z‖^m)) |>.exists
  change ‖W^m‖ / ‖z‖^m < (‖z‖ / wt m)^k at hk
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hk
  have hle := (spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow W (m+k) hz)).trans
    (tail_power m k)
  rw [norm_pow, pow_add, mul_comm (‖z‖^m), mul_comm (wt m ^ k)] at hle
  exact (not_lt_of_ge hle) hk

theorem explicit_lower (N : Op) (m : ℕ) (hn : N^m = 0) :
    1 / (4 * (m+1:ℝ) * (m+2:ℝ)) ≤ ‖N-W‖ := by
  have h := gap_bound N m hn
  have gap : wt m - wt (m+1) = 1 / ((m+1:ℝ) * (m+2:ℝ)) := by
    unfold wt
    push_cast
    rw [add_assoc]
    norm_num
    field_simp
    ring
  rw [gap] at h
  rw [mul_assoc, mul_comm 4, ← div_div]
  linarith

private theorem poly_bound (m : ℕ) (hm : 0 < m) :
    4 * (m+1:ℝ) * (m+2:ℝ) ≤ 24^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m; norm_num
    have h := ih (by omega)
    rw [pow_succ]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m:ℝ)]

theorem root_bound (N : Op) (m : ℕ) (hm : 0 < m) (hn : N^m = 0) :
    (1/24:ℝ) ≤ ‖W-N‖ ^ ((m:ℝ)⁻¹) := by
  have h : (1/24:ℝ)^m ≤ ‖W-N‖ := by
    rw [one_div, inv_pow, ← one_div, norm_sub_rev]
    exact (one_div_le_one_div_of_le (by positivity) (poly_bound m hm)).trans
      (explicit_lower N m hn)
  calc
    (1/24:ℝ) = ((1/24:ℝ)^m)^((m:ℝ)⁻¹) :=
      (Real.pow_rpow_inv_natCast (by norm_num) hm.ne').symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by positivity)

-- The extended nonnegative reals also cover unbounded sequences of errors.
theorem liminf_bound (N : ℕ → Op) (m : ℕ → ℕ) (hm : ∀ j, 0 < m j)
    (hn : ∀ j, N j ^ m j = 0) :
    ENNReal.ofReal (1/24) ≤
      liminf (fun j => ENNReal.ofReal (‖W-N j‖ ^ ((m j:ℝ)⁻¹))) atTop := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  exact Eventually.of_forall fun j => ENNReal.ofReal_le_ofReal (root_bound _ _ (hm j) (hn j))

theorem apostol_salinas :
    ∃ A : Op, spectralRadius ℂ A = 0 ∧
      ∀ (N : ℕ → Op) (m : ℕ → ℕ), (∀ j, 0 < m j) → (∀ j, N j ^ m j = 0) →
        0 < liminf (fun j => ENNReal.ofReal (‖A-N j‖ ^ ((m j:ℝ)⁻¹))) atTop := by
  refine ⟨W, quasi, ?_⟩
  intro N m hm hn
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 1/24))
    (liminf_bound N m hm hn)

#print axioms cone_step
#print axioms find_vector
#print axioms gap_bound
#print axioms quasi
#print axioms explicit_lower
#print axioms root_bound
#print axioms liminf_bound
#print axioms apostol_salinas

end NilpotentRates
