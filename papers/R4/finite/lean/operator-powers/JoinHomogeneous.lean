import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators

set_option autoImplicit false
noncomputable section
namespace JoinHomogeneous
open Finset Polynomial

abbrev Op (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Apply factor zero first; the ambient endomorphism algebra is not commutative. -/
def ordered (A B : Op E) (u : ℕ → ℂ) : ℕ → Op E
  | 0 => 1
  | n+1 => (B - u n • A) * ordered A B u n

def extend {D : ℕ} (u : Fin D → ℂ) (i : ℕ) : ℂ := if h : i < D then u ⟨i,h⟩ else 0

def form (A B : Op E) (n : ℕ) (p : ℂ[X]) : Op E :=
  ∑ k ∈ range (n+1), p.coeff k • (A^k * B^(n-k))

private theorem left_scale (A B : Op E) (c : ℂ) : (c • A) * B = c • (A * B) := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

private theorem right_scale (A B : Op E) (c : ℂ) : A * (c • B) = c • (A * B) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, map_smul]

theorem retain (A B : Op E) (hcomm : Commute A B) (n : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ n) :
    form A B (n+1) p = B * form A B n p := by
  unfold form
  rw [sum_range_succ, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hp), zero_smul,
    add_zero, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  rw [right_scale, ← mul_assoc, (hcomm.symm.pow_right k).eq, mul_assoc, ← pow_succ',
    show n+1-k = n-k+1 by omega]

theorem shift (A B : Op E) (n : ℕ) (p : ℂ[X]) (c : ℂ) :
    form A B (n+1) (p * C c * X) = (c • A) * form A B n p := by
  unfold form
  rw [sum_range_succ', coeff_mul_X_zero, zero_smul, add_zero, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [coeff_mul_X, coeff_mul_C, right_scale, left_scale, ← mul_assoc, ← pow_succ',
    Nat.succ_sub_succ_eq_sub, mul_smul]

theorem step (A B : Op E) (hcomm : Commute A B) (n : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ n)
    (c : ℂ) : form A B (n+1) (p * (1 - C c * X)) = (B - c • A) * form A B n p := by
  rw [mul_sub, mul_one, ← mul_assoc, sub_mul, ← retain A B hcomm n p hp, ← shift A B n p c]
  simp only [form, coeff_sub, sub_smul, sum_sub_distrib]

private theorem deg (u : ℕ → ℂ) (n : ℕ) : (∏ i ∈ range n, (1 - C (u i) * X)).natDegree ≤ n := by
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range n, 1 := by
      apply sum_le_sum
      intro i _
      exact (natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le (u i) X).trans (by simp)))
    _ = n := by simp

theorem expansion (A B : Op E) (u : ℕ → ℂ) (hcomm : Commute A B) (n : ℕ) :
    ordered A B u n = form A B n (∏ i ∈ range n, (1 - C (u i) * X)) := by
  induction n with
  | zero => simp [ordered, form]
  | succ n ih => rw [ordered, ih, prod_range_succ, step A B hcomm n _ (deg u n)]

theorem nilpotent {d D : ℕ} (A B : Op E) (u : Fin D → ℂ) (hcomm : Commute A B) (hA : A^d=0)
    (hc : ∀ k : ℕ, 0 < k → k < d → (∏ i, (1 - C (u i) * X)).coeff k = 0)
    (hz : ordered A B (extend u) D = 0) : B^D = 0 := by
  have hp : (∏ i ∈ range D, (1 - C (extend u i) * X)) = ∏ i, (1 - C (u i) * X) := by
    rw [← Fin.prod_univ_eq_prod_range]
    simp [extend]
  rw [expansion A B _ hcomm, hp, form, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos D))] at hz
  · simpa [coeff_zero_prod] using hz
  · intro k _ hn
    by_cases h : k < d
    · rw [hc k (Nat.pos_of_ne_zero hn) h, zero_smul]
    · rw [pow_eq_zero_of_le (le_of_not_gt h) hA, zero_mul, smul_zero]

#print axioms retain
#print axioms shift
#print axioms step
#print axioms expansion
#print axioms nilpotent
end JoinHomogeneous
