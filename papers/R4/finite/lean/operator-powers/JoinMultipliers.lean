import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section
namespace JoinMultipliers
open Polynomial

/-- A finite list of multipliers, retaining repetitions. -/
def factors (m : Multiset ℂ) : ℂ[X] :=
  (m.map fun z => 1 - C z * X).prod

private theorem factors_add (m p : Multiset ℂ) : factors (m + p) = factors m * factors p := by
  simp [factors]

private theorem reversed (m : Multiset ℂ) :
    factors m = ((m.map fun z => X - C z).prod).reverse := by
  induction m using Multiset.induction_on with
  | empty => simp [factors, Polynomial.reverse, reflect_one]
  | cons z m ih =>
    have h : (X - C z).reverse = 1 - C z * X := by
      rw [Polynomial.reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C, pow_one]
    unfold factors at *
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        reverse_mul_of_domain, h, ih]

/-- A complete block of roots changes only powers divisible by k. -/
theorem block {k : ℕ} (hk : 0 < k) (c : ℂ) :
    factors (nthRoots k c) = 1 - C c * X^k := by
  rw [reversed, nthRoots,
      ← eq_prod_roots_of_monic_of_splits_id (monic_X_pow_sub_C c hk.ne') (IsAlgClosed.splits _),
      Polynomial.reverse, natDegree_X_pow_sub_C, reflect_sub, reflect_monomial,
      revAt_le (le_refl k), Nat.sub_self, pow_zero, reflect_C]

private theorem block_power {k : ℕ} (hk : 0 < k) (c : ℂ) (N : ℕ) :
    factors (N • nthRoots k c) = (1 - C c * X^k)^N := by
  rw [← block hk c]
  simp only [factors, Multiset.map_nsmul, Multiset.prod_nsmul]

private theorem step_coeff (p : ℂ[X]) (k j : ℕ) (c : ℂ) :
    (p * (1 - C c * X^k)).coeff j = p.coeff j -
      (if k ≤ j then p.coeff (j-k) * c else 0) := by
  rw [mul_sub, mul_one, ← mul_assoc, coeff_sub, coeff_mul_X_pow', coeff_mul_C]

private theorem lower_coeff (p : ℂ[X]) {k j : ℕ} (hj : j < k) (c : ℂ) (N : ℕ) :
    (p * (1 - C c * X^k)^N).coeff j = p.coeff j := by
  induction N with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, step_coeff, if_neg (not_le.mpr hj), sub_zero, ih]

/-- The first affected coefficient changes linearly in the number of repeated blocks. -/
theorem pivot {p : ℂ[X]} (h : p.coeff 0 = 1) {k : ℕ} (hk : 0 < k) (c : ℂ) (N : ℕ) :
    (p * (1 - C c * X^k)^N).coeff k = p.coeff k - (N:ℂ)*c := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, step_coeff, if_pos (le_refl k), Nat.sub_self,
        lower_coeff p hk, h, ih, Nat.cast_succ, add_mul, one_mul, sub_sub]

/-- Correct a prescribed coefficient using only multipliers of norm at most τ. -/
theorem correct {p : ℂ[X]} (h : p.coeff 0 = 1) {k : ℕ} (hk : 0 < k)
    {τ : ℝ} (hτ : 0 < τ) : ∃ m : Multiset ℂ, (∀ z ∈ m, ‖z‖ ≤ τ) ∧
      (∀ j < k, (p * factors m).coeff j = p.coeff j) ∧ (p * factors m).coeff k = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (‖p.coeff k‖ / τ^k)
  have hpos : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hN
  have hn : 0 < N := by exact_mod_cast hpos
  have hnc : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let c := p.coeff k / (N:ℂ)
  have hc : ‖c‖ ≤ τ^k := by
    unfold c
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hpos, mul_comm]
    exact ((div_lt_iff₀ (pow_pos hτ k)).mp hN).le
  refine ⟨N • nthRoots k c, ?_, ?_, ?_⟩
  · intro z hz
    have eq := (mem_nthRoots hk).mp (Multiset.mem_nsmul.mp hz).2
    rw [← pow_le_pow_iff_left₀ (norm_nonneg z) hτ.le hk.ne', ← norm_pow, eq]
    exact hc
  · intro j hj
    rw [block_power hk, lower_coeff p hj]
  · rw [block_power hk, pivot h hk]
    exact sub_eq_zero.mpr (mul_div_cancel₀ (p.coeff k) hnc).symm

private theorem at_zero (m : Multiset ℂ) : (factors m).coeff 0 = 1 := by
  induction m using Multiset.induction_on with
  | empty => simp [factors]
  | cons z m ih =>
    simp only [factors, Multiset.map_cons, Multiset.prod_cons, coeff_zero_eq_eval_zero] at *
    simp [ih]

/-- The correction works for every polynomial whose degree-zero coefficient is one. -/
theorem cancel_below {p : ℂ[X]} (h : p.coeff 0 = 1) (d : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ m : Multiset ℂ, (∀ z ∈ m, ‖z‖ ≤ τ) ∧
      ∀ j : ℕ, 0 < j → j < d → (p * factors m).coeff j = 0 := by
  induction d with
  | zero => exact ⟨0, by simp, fun j _ hj => by omega⟩
  | succ d ih =>
    obtain ⟨m,hm,hprev⟩ := ih
    by_cases hd : d = 0
    · exact ⟨m,hm,fun j hj hj' => by omega⟩
    have hzero : (p * factors m).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero, h,
          ← coeff_zero_eq_eval_zero, at_zero, one_mul]
    obtain ⟨q,hq,hlow,heq⟩ := correct hzero (Nat.pos_of_ne_zero hd) hτ
    refine ⟨m + q, ?_, ?_⟩
    · intro z hz
      exact (Multiset.mem_add.mp hz).elim (hm z) (hq z)
    · intro j hj hj'
      rw [factors_add, ← mul_assoc]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hlt|rfl
      · rw [hlow j hlt, hprev j hj hlt]
      · exact heq

private theorem pad (m : Multiset ℂ) {τ : ℝ} (hτ : 0 < τ)
    (hm : ∀ z ∈ m, ‖z‖ ≤ τ) (n : ℕ) (hn : m.card ≤ n) :
    ∃ f : Fin n → ℂ, (∀ i, ‖f i‖ ≤ τ) ∧ (∏ i, (1 - C (f i) * X)) = factors m := by
  let l := m.toList ++ List.replicate (n - m.card) (0:ℂ)
  have hlen : n = l.length := by simp [l, Nat.add_sub_of_le hn]
  suffices h : ∃ f : Fin l.length → ℂ, (∀ i, ‖f i‖ ≤ τ) ∧
      (∏ i, (1 - C (f i) * X)) = factors m by
    exact hlen.symm ▸ h
  refine ⟨l.get, ?_, ?_⟩
  · intro i
    rcases List.mem_append.mp (l.get_mem i) with hi|hi
    · exact hm _ (Multiset.mem_toList.mp hi)
    · rw [(List.mem_replicate.mp hi).2, norm_zero]
      exact hτ.le
  · let g : ℂ → ℂ[X] := fun z => 1 - C z * X
    change (∏ i, (g ∘ l.get) i) = factors m
    rw [← List.prod_ofFn, ← List.map_ofFn, List.ofFn_get]
    simp only [l, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
    have hz : g 0 = 1 := by simp [g]
    rw [hz, one_pow, mul_one, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rfl

private theorem endpoints (u v : ℂ) (m : ℕ) (f : Fin m → ℂ) {τ : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ τ) :
    ∃ a : Fin (m+1+1) → ℂ, a 0 = u ∧ a (Fin.last (m+1)) = v ∧
      (∀ i, i ≠ 0 → i ≠ Fin.last (m+1) → ‖a i‖ ≤ τ) ∧
      (∏ i, (1 - C (a i) * X)) =
        ((1 - C u * X) * (1 - C v * X)) * (∏ i, (1 - C (f i) * X)) := by
  let b : Fin (m+1) → ℂ := Fin.snoc (α := fun _ => ℂ) f v
  let a : Fin (m+1+1) → ℂ := Fin.cons (α := fun _ => ℂ) u b
  refine ⟨a, Fin.cons_zero _ _, ?_, ?_, ?_⟩
  · rw [← Fin.succ_last, show a = Fin.cons (α := fun _ => ℂ) u b from rfl, Fin.cons_succ]
    exact Fin.snoc_last _ _
  · intro i
    refine Fin.cases (fun h => (h rfl).elim) ?_ i
    intro j
    refine Fin.lastCases ?_ ?_ j
    · intro _ h
      exact (h (Fin.succ_last m)).elim
    · intro r _ _
      simpa only [a, b, Fin.cons_succ, Fin.snoc_castSucc] using hf r
  · rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    simp only [a, b, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last]
    rw [mul_comm (∏ i, (1 - C (f i) * X)), mul_assoc]

/-- Endpoints may be fixed in advance. Interior slots are arbitrarily small, and any
    sufficiently large common slot count works, by padding with zeros. -/
theorem exists_multipliers (u v : ℂ) (d : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ a : Fin (n+1) → ℂ, a 0 = u ∧ a (Fin.last n) = v ∧
      (∀ i, i ≠ 0 → i ≠ Fin.last n → ‖a i‖ ≤ τ) ∧
      ∀ k : ℕ, 0 < k → k < d → (∏ i, (1 - C (a i) * X)).coeff k = 0 := by
  let p := (1 - C u * X) * (1 - C v * X)
  have hp : p.coeff 0 = 1 := by simp [p, coeff_zero_eq_eval_zero]
  obtain ⟨m,hm,h⟩ := cancel_below hp d hτ
  refine ⟨m.card+1, ?_⟩
  rintro (_|n) hn
  · omega
  obtain ⟨f,hf,hprod⟩ := pad m hτ hm n (Nat.le_of_succ_le_succ hn)
  obtain ⟨a,ha,hb,hi,he⟩ := endpoints u v n f hf
  refine ⟨a,ha,hb,hi,?_⟩
  rw [he,hprod]
  exact h

#print axioms block
#print axioms pivot
#print axioms correct
#print axioms cancel_below
#print axioms exists_multipliers
end JoinMultipliers
