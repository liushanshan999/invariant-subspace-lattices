import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- Arithmetic core of the quantitative cube-zero propagation argument.
   This file does not formalize C*-algebras, Stinespring dilation,
   operator-system lifting, or the random-matrix limit. -/
noncomputable section
namespace CubicGapArithmetic
open Filter Topology

theorem column_error {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) (t ε : ℝ) (ht : 0 ≤ t) (hε : ε ≤ t)
    (hx : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 + 2 * t)
    (hy : ‖y‖ ^ 2 - ε ≤ inner ℝ x y) :
    ‖x - y‖ ≤ 2 * Real.sqrt t := by
  have h : ‖x - y‖ ^ 2 ≤ 4 * t := by
    rw [norm_sub_sq_real]
    linarith
  nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg t, norm_nonneg (x - y)]

theorem next_tolerance (t e : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (he0 : 0 ≤ e)
    (he : e ^ 2 ≤ t ^ 2 + 32 * Real.sqrt t) :
    e ≤ 6 * Real.sqrt (Real.sqrt t) := by
  have hsqrt : t ≤ Real.sqrt t :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (t - 1)])
  have hterm : t ^ 2 ≤ Real.sqrt t := by
    calc
      t ^ 2 ≤ t := by nlinarith [sq_nonneg (t - 1)]
      _ ≤ Real.sqrt t := hsqrt
  have he' : e ^ 2 ≤ 36 * Real.sqrt t := by nlinarith
  have hroot : 0 ≤ 6 * Real.sqrt (Real.sqrt t) := by positivity
  have hroot2 :
      (6 * Real.sqrt (Real.sqrt t)) ^ 2 = 36 * Real.sqrt t := by
    rw [show (6 * Real.sqrt (Real.sqrt t)) ^ 2 =
      36 * (Real.sqrt (Real.sqrt t)) ^ 2 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg t)]
  nlinarith

theorem initial_tolerance (e t eps : ℝ) (ht0 : 0 ≤ t)
    (h : (1 - eps) ^ 2 ≤ 1 - (1 - 6 * (1 / 4 : ℝ) ^ 2) * e ^ 2)
    (hε : eps = t ^ 2 / 4) :
    e ≤ t := by
  nlinarith [sq_nonneg eps]

theorem contraction_to_ucp (ε c : ℝ) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hc : c = (ε / 4) ^ 2) :
    0 < c ∧ Real.sqrt (2 * c) + c ≤ ε := by
  subst c
  refine ⟨by positivity, ?_⟩
  have hs : Real.sqrt (2 * (ε / 4) ^ 2) ≤ ε / 2 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith [sq_nonneg ε]
  nlinarith

theorem free_group_numeric_gap :
    (3:ℝ) / 4 * (4 - 2 * Real.sqrt 3) > 3 / 8 := by
  have hs : Real.sqrt 3 < 7 / 4 := by
    have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hs2 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith

theorem propagation_contradiction :
    (17:ℝ) / 64 < (3:ℝ) / 4 * (4 - 2 * Real.sqrt 3) := by
  have h := free_group_numeric_gap
  norm_num at h ⊢
  linarith

theorem compression_liminf (v err : ℕ → ℝ) (c M : ℝ)
    (hv : ∀ h, v h ≤ M) (he : Tendsto err atTop (𝓝 0))
    (hcomp : ∀ h, 10 ≤ h → 1 + c - err (h / 10) < v h) :
    1 + c ≤ liminf v atTop := by
  have hb : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) v :=
    ⟨M, eventually_map.mpr (Eventually.of_forall hv)⟩
  have he' : Tendsto (fun h : ℕ => err (h / 10)) atTop (𝓝 0) :=
    he.comp (Nat.tendsto_div_const_atTop (by norm_num : (10 : ℕ) ≠ 0))
  by_contra! h
  obtain ⟨z, hz, hz'⟩ := exists_between h
  apply hz.not_ge
  apply le_liminf_of_le hb.isCoboundedUnder_ge
  have hx := (tendsto_order.mp he').2 (1 + c - z) (by linarith)
  filter_upwards [hx, eventually_ge_atTop (10 : ℕ)] with k hk h10
  linarith [hcomp k h10]

#print axioms column_error
#print axioms next_tolerance
#print axioms initial_tolerance
#print axioms contraction_to_ucp
#print axioms free_group_numeric_gap
#print axioms propagation_contradiction
#print axioms compression_liminf
end CubicGapArithmetic
