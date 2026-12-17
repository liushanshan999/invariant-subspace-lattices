import OrbitSeqFinite
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open Finset OrbitRows
open scoped ENNReal

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Jensen with the unused mass placed at zero. -/
theorem row_jensen (w z : X → ℝ) (hw : ∀ k, 0 ≤ w k) (hz : ∀ k, 0 ≤ z k)
    (h : ∑ k, w k ≤ 1) {r : ℝ} (hr : 1 ≤ r) :
    (∑ k, w k * z k) ^ r ≤ ∑ k, w k * z k ^ r := by
  have q := (convexOn_rpow hr).map_add_sum_le (t := univ) (w := w) (p := z)
    (fun i _ => hw i) (sub_add_cancel 1 (∑ k, w k)) (fun i _ => hz i)
    (sub_nonneg.mpr h) (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
  simpa only [smul_eq_mul,Real.zero_rpow (zero_lt_one.trans_le hr).ne',mul_zero,zero_add]
    using q

theorem mass_contraction (W : X → Y → ℝ) (z : X → ℝ)
    (hw : ∀ i j, 0 ≤ W i j) (hz : ∀ k, 0 ≤ z k)
    (col : ∀ i, ∑ j, W i j ≤ 1) (row : ∀ j, ∑ i, W i j ≤ 1)
    {r : ℝ} (hr : 1 ≤ r) :
    ∑ j, (∑ i, W i j * z i) ^ r ≤ ∑ i, z i ^ r := by
  apply (sum_le_sum fun j _ =>
    row_jensen (fun i => W i j) z (fun i => hw i j) hz (row j) hr).trans
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (hz i) r) (col i)

variable [DecidableEq X] (T : (X → ℂ) →ₗ[ℂ] (Y → ℂ))

def coeff (i : X) := T (fun x => if x = i then 1 else 0)

omit [Fintype Y] in
theorem row_sum (v : X → ℂ) (j : Y) :
    ‖T v j‖ ≤ ∑ i, ‖coeff T i j‖ * ‖v i‖ := by
  have e : v = ∑ i, v i • (fun x : X => if x = i then (1:ℂ) else 0) := by
    funext x
    simp [Finset.sum_apply]
  nth_rw 1 [e]
  rw [map_sum,Finset.sum_apply]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [map_smul,Pi.smul_apply,norm_smul,mul_comm]
  exact le_rfl

theorem schur_one (p : Scale) (h : Bound (coeff T) 1) (v : X → ℂ) :
    size p (T v) ≤ size p v := by
  by_cases hp : p.val = ∞
  · have eq : p = supScale := Subtype.ext hp
    subst p
    rw [size_sup,size_sup]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    apply (row_sum T v j).trans
    apply le_trans _ (mul_le_of_le_one_left (norm_nonneg v) (h.2 j))
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _)
  have hr := real_one_le p hp
  have hr' := zero_lt_one.trans_le hr
  rw [← Real.rpow_le_rpow_iff (size_nonneg _ _) (size_nonneg _ _) hr',
    size_pow p hp,size_pow p hp]
  apply le_trans _ (mass_contraction (fun i j => ‖coeff T i j‖) (fun i => ‖v i‖)
    (fun _ _ => norm_nonneg _) (fun _ => norm_nonneg _) h.1 h.2 hr)
  exact sum_le_sum fun j _ => Real.rpow_le_rpow (norm_nonneg _) (row_sum T v j) hr'.le

#print axioms row_jensen
#print axioms mass_contraction
#print axioms row_sum
#print axioms schur_one
end OrbitSeq
