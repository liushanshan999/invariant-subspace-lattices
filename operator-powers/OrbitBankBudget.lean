import OrbitBankLink

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice
open Finset
variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- A polynomial vanishing at zero incurs no cost on the zero bank.
The two half-budgets from the triangular stage pay for splicing. -/
theorem linked_poly {W V : Op X} {A : Op (X ⊕ Z)} {N : ℕ} {ε r : ℝ}
    (h : Stable A (paired W 0) N ε) (he : ε ≤ 1) (hr : 0 ≤ r)
    (s : Finset ℕ) (a : ℕ → ℂ) (deg : ∀ i ∈ s, 0 < i ∧ i < N)
    (cost : (∑ i ∈ s, ‖a i‖) ≤ r/2)
    (old : Good ((∑ i ∈ s, a i • W^i) - V) (r/2)) :
    Good ((∑ i ∈ s, a i • A^i) - paired V 0) r := by
  have small := h.2 s (fun i hi => mem_range.mpr (deg i hi).2) a
  have le : ε * (∑ i ∈ s, ‖a i‖) ≤ r/2 :=
    (mul_le_of_le_one_left (sum_nonneg fun _ _ => norm_nonneg _) he).trans cost
  have zero : (∑ i ∈ s, a i • (0 : Op Z)^i) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [zero_pow (deg i hi).1.ne',smul_zero]
  have hz : Good (0 : Op Z) (r/2) := by
    have hh : Good (0 : Op Z) 0 := by simp [Good,Bound,columns]
    exact Bound.mono hh (by positivity)
  have ref : Good ((∑ i ∈ s, a i • paired W (0 : Op Z)^i) - paired V 0) (r/2) := by
    rw [paired_poly,zero,paired_sub,sub_zero]
    simpa only [max_self] using paired_good old hz
  have res := Good.plus (Y := (∑ i ∈ s, a i • A^i) - ∑ i ∈ s, a i • paired W (0 : Op Z)^i)
    (Bound.mono small le) ref
  rwa [sub_add_sub_cancel,add_halves] at res

#print axioms linked_poly
end OrbitRows.Splice
