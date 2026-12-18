import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace JoinInterpolation
open Finset Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Cardinal polynomials, with a forced zero at the unused slot. -/
def cardPoly (u : ι → ℂ) (i : ι) : ℂ[X] :=
  X * C (u i)⁻¹ * ∏ j ∈ univ.erase i, (C (u i - u j)⁻¹ * (X - C (u j)))

theorem degree_bound (u : ι → ℂ) (i : ι) :
    (cardPoly u i).natDegree ≤ Fintype.card ι := by
  unfold cardPoly
  refine (natDegree_mul_le).trans ?_
  have hx : (X * C (u i)⁻¹).natDegree ≤ 1 := by
    simpa using (natDegree_mul_le (p := X) (q := C (u i)⁻¹))
  have hp : (∏ j ∈ univ.erase i, (C (u i - u j)⁻¹ * (X - C (u j)))).natDegree ≤
      ∑ _j ∈ univ.erase i, (1:ℕ) := by
    refine (natDegree_prod_le _ _).trans ?_
    exact sum_le_sum (fun j _ => (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _))
  refine (Nat.add_le_add hx hp).trans ?_
  rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ _), card_univ]
  have h := Fintype.card_pos_iff.mpr (Nonempty.intro i)
  omega

theorem cardinal (u : ι → ℂ) (inj : Function.Injective u) (nz : ∀ i, u i ≠ 0) (i j : ι) :
    (cardPoly u i).eval (u j) = if i = j then 1 else 0 := by
  unfold cardPoly
  rw [eval_mul, eval_mul, eval_X, eval_C, eval_prod]
  by_cases ij : i = j
  · subst j
    rw [if_pos rfl, mul_inv_cancel₀ (nz i), one_mul]
    apply prod_eq_one
    intro l hl
    have h : u i - u l ≠ 0 := sub_ne_zero.mpr (inj.ne (Ne.symm (mem_erase.mp hl).1))
    simp only [eval_mul, eval_sub, eval_C, eval_X, inv_mul_cancel₀ h]
  · rw [if_neg ij, prod_eq_zero (mem_erase.mpr ⟨Ne.symm ij, mem_univ _⟩) (by simp), mul_zero]

def slots (B : ℕ) := (Finset.range (B+1)).erase 0

theorem slot_bounds {r B : ℕ} (h : r ∈ slots B) : 0 < r ∧ r ≤ B := by
  obtain ⟨hn,hr⟩ := mem_erase.mp h
  exact ⟨Nat.pos_of_ne_zero hn, Nat.le_of_lt_succ (mem_range.mp hr)⟩

theorem basis_sum (u : ι → ℂ) (inj : Function.Injective u) (nz : ∀ i, u i ≠ 0) (i j : ι) :
    ∑ r ∈ slots (Fintype.card ι), (cardPoly u i).coeff r * (u j)^r = if i = j then 1 else 0 := by
  rw [← cardinal u inj nz, eval_eq_sum_range' (Nat.lt_succ_of_le (degree_bound u i))]
  have hz : (cardPoly u i).coeff 0 = 0 := by simp [coeff_zero_eq_eval_zero, cardPoly]
  unfold slots
  rw [← add_sum_erase _ (fun r => (cardPoly u i).coeff r * (u j)^r)
    (mem_range.mpr (Nat.succ_pos (Fintype.card ι))), hz, zero_mul, zero_add]

def weights (u target : ι → ℂ) (r : ℕ) : ℂ :=
  ∑ i, target i * (cardPoly u i).coeff r

theorem interpolate (u : ι → ℂ) (inj : Function.Injective u) (nz : ∀ i, u i ≠ 0)
    (target : ι → ℂ) (j : ι) :
    ∑ r ∈ slots (Fintype.card ι), weights u target r * (u j)^r = target j := by
  simp only [weights, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, basis_sum u inj nz]
  simp

theorem weight_bound (u target : ι → ℂ) (r : ℕ) {M : ℝ} (h : ∀ i, ‖target i‖ ≤ M) :
    ‖weights u target r‖ ≤ M * ∑ i, ‖(cardPoly u i).coeff r‖ := by
  unfold weights
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "EndOp" => E →L[ℂ] E

private theorem scale_right (U V : EndOp) (c : ℂ) : U * (c • V) = c • (U * V) := by
  ext x
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, map_smul]

private theorem scale_pow (U : EndOp) (c : ℂ) (n : ℕ) : (c • U)^n = c^n • U^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, scale_right, pow_succ c, mul_comm (c^n) c, mul_smul, pow_succ U]
    congr 1

/-- The same polynomial, not a different polynomial for each colour. -/
def lift (u target : ι → ℂ) (ε : ℂ) (d e : ℕ) (W : EndOp) : EndOp :=
  ∑ r ∈ slots (Fintype.card ι), (weights u target r * (ε^r)⁻¹) • W^(e+(d-1)*r)

theorem remove_pole (W Y : EndOp) {d e r : ℕ} (hd : 0 < d) (hr : r ≤ e)
    {ε : ℂ} (hε : ε ≠ 0) (h : W^d = ε • Y) :
    (ε^r)⁻¹ • W^(e+(d-1)*r) = W^(e-r) * Y^r := by
  have h1 : e+(d-1)*r = e-r + d*r := by
    rw [Nat.sub_mul, Nat.one_mul]
    have : r ≤ d*r := by simpa using Nat.mul_le_mul_right r hd
    omega
  rw [h1,pow_add,pow_mul,h,scale_pow,scale_right,inv_smul_smul₀ (pow_ne_zero _ hε)]

theorem lift_eq (u target : ι → ℂ) (W Y : EndOp) {d e : ℕ} (hd : 0 < d)
    (he : Fintype.card ι ≤ e) {ε : ℂ} (hε : ε ≠ 0) (h : W^d = ε • Y) :
    lift u target ε d e W = ∑ r ∈ slots (Fintype.card ι), weights u target r • (W^(e-r) * Y^r) := by
  apply sum_congr rfl
  intro r hr
  rw [mul_smul, remove_pole W Y hd ((slot_bounds hr).2.trans he) hε h]

theorem ideal_slot (u target : ι → ℂ) (inj : Function.Injective u) (nz : ∀ i, u i ≠ 0)
    (j : ι) {e : ℕ} (he : Fintype.card ι ≤ e) (T : EndOp) :
    ∑ r ∈ slots (Fintype.card ι), weights u target r • (T^(e-r) * (u j • T)^r) =
      target j • T^e := by
  calc
    _ = ∑ r ∈ slots (Fintype.card ι), (weights u target r * (u j)^r) • T^e := by
      apply sum_congr rfl
      intro r hr
      rw [scale_pow, scale_right, ← pow_add, Nat.sub_add_cancel ((slot_bounds hr).2.trans he),
        mul_smul]
    _ = _ := by rw [← sum_smul, interpolate u inj nz target]

theorem zero_slot (u target : ι → ℂ) (T : EndOp) (e : ℕ) :
    ∑ r ∈ slots (Fintype.card ι), weights u target r • (T^(e-r) * (0:EndOp)^r) = 0 := by
  apply sum_eq_zero
  intro r hr
  simp [zero_pow (slot_bounds hr).1.ne']

def nodes (i : Fin 8) : ℂ := ((i.val:ℂ) + 1)⁻¹

theorem eight (target : Fin 8 → ℂ) (j : Fin 8) :
    ∑ r ∈ slots 8, weights nodes target r * (nodes j)^r = target j := by
  have inj : Function.Injective nodes := by
    intro i l h
    unfold nodes at h
    apply Fin.ext
    exact_mod_cast add_right_cancel (inv_injective h)
  have nz : ∀ i, nodes i ≠ 0 := by
    intro i
    apply inv_ne_zero
    exact_mod_cast (Nat.succ_ne_zero i.val)
  simpa using interpolate nodes inj nz target j

variable [Nontrivial E]

private theorem power_error {T U : EndOp} (hT : ‖T‖ ≤ 1) (hU : ‖U‖ ≤ 1) (n : ℕ) :
    ‖T^n - U^n‖ ≤ (n:ℝ) * ‖T-U‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ‖U^n‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hU)
    have id : T^(n+1)-U^(n+1) = (T^n-U^n)*T + U^n*(T-U) := by
      rw [pow_succ, pow_succ, sub_mul, mul_sub, sub_add_sub_cancel]
    rw [id, Nat.cast_succ, add_mul, one_mul]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hT).trans ih)
    · exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)

private theorem product_error {W Y V Z : EndOp} {τ : ℝ} (hw : ‖W‖ ≤ 1) (hy : ‖Y‖ ≤ 1)
    (hv : ‖V‖ ≤ 1) (hz : ‖Z‖ ≤ 1) (wv : ‖W-V‖ ≤ τ) (yz : ‖Y-Z‖ ≤ 2*τ)
    (n r : ℕ) : ‖W^n*Y^r - V^n*Z^r‖ ≤ ((n:ℝ) + 2*r)*τ := by
  have a := (power_error hw hv n).trans (mul_le_mul_of_nonneg_left wv (Nat.cast_nonneg _))
  have b := (power_error hy hz r).trans (mul_le_mul_of_nonneg_left yz (Nat.cast_nonneg _))
  have c : ‖Y^r‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hy)
  have d : ‖V^n‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hv)
  have eq : W^n*Y^r - V^n*Z^r = (W^n-V^n)*Y^r + V^n*(Y^r-Z^r) := by
    rw [sub_mul, mul_sub, sub_add_sub_cancel]
  rw [eq]
  apply (norm_add_le _ _).trans
  have e := (norm_mul_le (W^n-V^n) (Y^r)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) c).trans a)
  have f := (norm_mul_le (V^n) (Y^r-Z^r)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) d).trans b)
  linarith only [e,f]

theorem lift_error (u target : ι → ℂ) {W Y V Z : EndOp} {τ M : ℝ} (hw : ‖W‖ ≤ 1) (hy : ‖Y‖ ≤ 1)
    (hv : ‖V‖ ≤ 1) (hz : ‖Z‖ ≤ 1) (wv : ‖W-V‖ ≤ τ) (yz : ‖Y-Z‖ ≤ 2*τ)
    {d e : ℕ} (hd : 0 < d) (he : Fintype.card ι ≤ e) {ε : ℂ} (hε : ε ≠ 0)
    (h : W^d = ε • Y) (hM : ∀ i, ‖target i‖ ≤ M) :
    ‖lift u target ε d e W - ∑ r ∈ slots (Fintype.card ι), weights u target r • (V^(e-r) * Z^r)‖ ≤
      (∑ r ∈ slots (Fintype.card ι), (M * ∑ i, ‖(cardPoly u i).coeff r‖) *
        (((e-r:ℕ):ℝ) + 2*r)) * τ := by
  rw [lift_eq u target W Y hd he hε h, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  rw [← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul (weight_bound u target r hM) (product_error hw hy hv hz wv yz (e-r) r)
    (norm_nonneg _) ((norm_nonneg _).trans (weight_bound u target r hM))

#print axioms degree_bound
#print axioms cardinal
#print axioms slot_bounds
#print axioms basis_sum
#print axioms interpolate
#print axioms weight_bound
#print axioms remove_pole
#print axioms lift_eq
#print axioms ideal_slot
#print axioms zero_slot
#print axioms eight
#print axioms lift_error
end JoinInterpolation
