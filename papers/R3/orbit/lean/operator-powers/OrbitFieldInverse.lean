import OrbitFieldRegular
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel

set_option autoImplicit false
noncomputable section
namespace OrbitField

def rinv (r : ℝ) (z : ℂ) := (1-cut r z) • z⁻¹

variable {r : ℝ}

theorem rinv_exact (hr : 0 < r) {z : ℂ} (h : 2*r ≤ ‖z‖) : rinv r z * z = 1 := by
  have nz : z ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < 2*r).trans_le h)
  rw [rinv,cut_out hr h,sub_zero,one_smul,inv_mul_cancel₀ nz]

theorem rinv_bound (hr : 0 < r) (z : ℂ) : ‖rinv r z‖ ≤ r⁻¹ := by
  by_cases e : ‖z‖ ≤ r
  · rw [rinv,cut_in hr e,sub_self,zero_smul,norm_zero]
    positivity
  rw [rinv,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (cut_range r z).2),
    norm_inv]
  exact (mul_le_of_le_one_left (by positivity) (sub_le_self _ (cut_range r z).1)).trans
    (inv_anti₀ hr (le_of_not_ge e))

theorem rinv_out (hr : 0 < r) {x : ℂ} (hx : r < ‖x‖) (y : ℂ) :
    ‖rinv r x - rinv r y‖ ≤ 2/(r*r)*‖x-y‖ := by
  have e : rinv r x - rinv r y =
      (cut r y - cut r x) • x⁻¹ + (1-cut r y) • (x⁻¹-y⁻¹) := by
    simp only [rinv,smul_sub,sub_smul]
    abel
  have a : ‖(cut r y-cut r x) • x⁻¹‖ ≤ ‖x-y‖/(r*r) := by
    rw [norm_smul,Real.norm_eq_abs,abs_sub_comm,norm_inv]
    have le : ‖x‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr hx.le
    apply (mul_le_mul (cut_lip hr x y) le (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  have b : ‖(1-cut r y) • (x⁻¹-y⁻¹)‖ ≤ ‖x-y‖/(r*r) := by
    by_cases hy : ‖y‖ ≤ r
    · rw [cut_in hr hy,sub_self,zero_smul,norm_zero]
      positivity
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (cut_range r y).2)]
    apply (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (cut_range r y).1)).trans
    rw [← dist_eq_norm,dist_inv_inv₀ (norm_pos_iff.mp (hr.trans hx))
      (norm_pos_iff.mp (hr.trans (lt_of_not_ge hy))),dist_eq_norm]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (mul_le_mul hx.le (le_of_not_ge hy) hr.le (norm_nonneg _))
  rw [e]
  exact (norm_add_le _ _).trans ((add_le_add a b).trans (le_of_eq (by ring)))

theorem rinv_lip (hr : 0 < r) (x y : ℂ) :
    ‖rinv r x - rinv r y‖ ≤ 2/(r*r)*‖x-y‖ := by
  by_cases hx : ‖x‖ ≤ r
  · by_cases hy : ‖y‖ ≤ r
    · rw [rinv,rinv,cut_in hr hx,cut_in hr hy,sub_self,zero_smul,zero_smul,sub_zero,norm_zero]
      positivity
    rw [norm_sub_rev,norm_sub_rev x y]
    exact rinv_out hr (lt_of_not_ge hy) x
  exact rinv_out hr (lt_of_not_ge hx) y

theorem Regular.rinv {E : Type*} [PseudoMetricSpace E] {f : E → ℂ}
    (hf : Regular f) (hr : 0 < r) : Regular (fun x => OrbitField.rinv r (f x)) := by
  obtain ⟨K,hk,k⟩ := hf
  refine ⟨max r⁻¹ (2/(r*r)*K),by positivity,
    fun x => (rinv_bound hr _).trans (le_max_left _ _),?_⟩
  intro x y
  apply (rinv_lip hr _ _).trans
  apply (mul_le_mul_of_nonneg_left (k.2 x y) (by positivity : 0 ≤ 2/(r*r))).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

#print axioms rinv_exact
#print axioms rinv_bound
#print axioms rinv_out
#print axioms rinv_lip
#print axioms Regular.rinv
end OrbitField
