import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace OrbitPower
open Filter Topology Polynomial

/-- Multiplicative induction with nonempty products. In particular both zero
and one are represented by at least one bounded affine factor. -/
theorem affine_induction (P : ℂ[X] → Prop)
    (aff : ∀ a b : ℂ, ‖a‖ + ‖b‖ ≤ 2 → P (C a + C b * X))
    (prod : ∀ p r, P p → P r → P (p * r)) (p : ℂ[X]) : P p := by
  have small (a : ℂ) (ha : ‖a‖ ≤ 2) : P (C a) := by
    simpa using aff a 0 (by simpa using ha)
  have two : P (C 2) := small _ (by norm_num)
  have one : P 1 := by simpa using small 1 (by norm_num)
  have twos (n : ℕ) : P (C ((2 : ℂ) ^ n)) := by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ, map_mul]; exact prod _ _ ih two
  have scalar (a : ℂ) : P (C a) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖a‖ (show (1 : ℝ) < 2 by norm_num)
    have ha : ‖a / 2 ^ n‖ ≤ 2 := by
      rw [norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact (div_le_one_of_le₀ hn.le (norm_nonneg a |>.trans hn.le)).trans (by norm_num)
    have h := prod _ _ (small _ ha) (twos n)
    rw [← map_mul, div_mul_cancel₀ _ (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0))] at h
    exact h
  have linear (z : ℂ) : P (X - C z) := by
    by_cases hz : ‖z‖ ≤ 1
    · simpa only [map_neg, map_one, one_mul, add_comm, sub_eq_add_neg] using
        aff (-z) 1 (by rw [norm_neg, norm_one]; linarith)
    have hn : z ≠ 0 := by intro e; simp [e] at hz
    have hi : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_not_ge hz)
    have h := prod _ _ (scalar (-z))
      (aff 1 (-(z⁻¹)) (by rw [norm_one, norm_neg]; linarith))
    rw [mul_add, map_one, mul_one, ← mul_assoc, ← map_mul, neg_mul_neg,
      mul_inv_cancel₀ hn, map_one, one_mul, map_neg, add_comm, ← sub_eq_add_neg] at h
    exact h
  have roots (m : Multiset ℂ) : P (m.map fun z => X - C z).prod := by
    induction m using Multiset.induction_on with
    | empty => simpa using one
    | cons z m ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact prod _ _ (linear z) ih
  rw [eq_prod_roots_of_splits_id (IsAlgClosed.splits p)]
  exact prod _ _ (scalar _) (roots _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Strong convergence is stable under a product along the same index when
the left sequence is uniformly bounded. -/
theorem strong_mul (A B : ℕ → E →L[ℂ] E) (U V : E →L[ℂ] E) (D : ℝ)
    (bound : ∀ j, ‖A j‖ ≤ D)
    (left : ∀ x, Tendsto (fun j => A j x) atTop (𝓝 (U x)))
    (right : ∀ x, Tendsto (fun j => B j x) atTop (𝓝 (V x)))
    (x : E) : Tendsto (fun j => (A j * B j) x) atTop (𝓝 ((U * V) x)) := by
  have h : Tendsto (fun j => A j (B j x - V x)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun j => ((A j).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (bound j) (norm_nonneg _)))
    simpa using ((right x).sub (tendsto_const_nhds (x := V x))).norm.const_mul D
  simpa only [ContinuousLinearMap.mul_apply, map_sub, sub_add_cancel, zero_add] using
    h.add (left (V x))

variable {I : Type} {F : I → Type} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℂ (F i)]

/-- One sequence of powers works simultaneously on the full family.
The exponent `k` in the bound counts the factors in the induction. -/
def Approx (T : ∀ i, F i →L[ℂ] F i) (q : ℕ) (p : ℂ[X]) : Prop :=
  ∃ (k : ℕ) (n : ℕ → ℕ), 0 < k ∧ Tendsto n atTop atTop ∧
    (∀ i j, ‖(T i ^ q) ^ n j‖ ≤ (21 : ℝ) ^ k) ∧
    ∀ i (x : F i), Tendsto (fun j => ((T i ^ q) ^ n j) x) atTop (𝓝 (aeval (T i) p x))

theorem polynomial_powers (T : ∀ i, F i →L[ℂ] F i) (q : ℕ)
    (aff : ∀ a b : ℂ, ‖a‖ + ‖b‖ ≤ 2 → ∃ n : ℕ → ℕ,
      Tendsto n atTop atTop ∧ (∀ i j, ‖(T i ^ q) ^ n j‖ ≤ 21) ∧
      ∀ i (x : F i), Tendsto (fun j => ((T i ^ q) ^ n j) x) atTop (𝓝 (a • x + b • T i x)))
    (p : ℂ[X]) : Approx T q p := by
  apply affine_induction (Approx T q) _ _ p
  · intro a b hab
    obtain ⟨n, hn, bound, lim⟩ := aff a b hab
    refine ⟨1, n, Nat.zero_lt_one, hn, by simpa using bound, ?_⟩
    intro i x
    simpa only [map_add, map_mul, aeval_C, aeval_X, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.algebraMap_apply] using lim i x
  · rintro s r ⟨k, n, hk, hn, bn, ln⟩ ⟨l, m, _, _, bm, lm⟩
    refine ⟨k + l, (fun j => n j + m j), Nat.add_pos_left hk _,
      tendsto_atTop_mono (fun j => Nat.le_add_right (n j) (m j)) hn, ?_, ?_⟩
    · intro i j
      rw [pow_add, pow_add]
      exact (norm_mul_le _ _).trans (mul_le_mul (bn i j) (bm i j) (norm_nonneg _)
        ((norm_nonneg _).trans (bn i j)))
    · intro i x
      simp only [pow_add, map_mul]
      exact strong_mul _ _ _ _ _ (bn i) (ln i) (lm i) x

/-- Every tail of the orbit has exactly the polynomial orbit closure. -/
theorem tail_closure (T : ∀ i, F i →L[ℂ] F i) (q : ℕ)
    (powers : ∀ p, Approx T q p) (i : I) (x : F i) (N : ℕ) :
    closure {y | ∃ n : ℕ, N ≤ n ∧ ((T i ^ q) ^ n) x = y} =
      closure (Set.range fun p : ℂ[X] => aeval (T i) p x) := by
  apply le_antisymm
  · apply closure_mono
    rintro y ⟨n, _, rfl⟩
    exact ⟨(X ^ q) ^ n, by simp⟩
  · apply closure_minimal _ isClosed_closure
    rintro y ⟨p, rfl⟩
    obtain ⟨_, n, _, hn, _, lim⟩ := powers p
    apply mem_closure_of_tendsto (lim i x)
    filter_upwards [hn.eventually (eventually_ge_atTop N)] with j hj
    exact ⟨n j, hj, rfl⟩

#print axioms affine_induction
#print axioms strong_mul
#print axioms polynomial_powers
#print axioms tail_closure
end OrbitPower
