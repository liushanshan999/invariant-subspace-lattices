import CStarTest

set_option autoImplicit false
noncomputable section
namespace Recut
open Filter Topology
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] [Nontrivial A]

theorem strict_test (π : A →⋆ₐ[ℂ] B) {x : A} {l : Filter A}
    (hy : StrictLeft π l id x) (hs : StrictLeft π l star (star x))
    {R : ℝ} (h : ∀ᶠ y in l, ‖y‖ ≤ R) (c : A) (k : ℕ) (r : ℝ) :
    StrictLeft π l (fun y => square (test y c k r)) (square (test x c k r)) := by
  have y : StrictLeft π l (fun z => test z c k r) (test x c k r) :=
    ((hy.pow h k).sub_const c).smul _
  have s : StrictLeft π l (fun z => star (test z c k r)) (star (test x c k r)) := by
    have b : ∀ᶠ z in l, ‖star z‖ ≤ R := by simpa only [norm_star]
    simp only [test,star_smul,star_trivial,star_sub,star_pow]
    exact ((hs.pow b k).sub_const (star c)).smul _
  apply s.mul y (R := ‖r⁻¹‖ * (R^k+‖c‖))
  filter_upwards [h] with z hz
  rw [test,norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add_right ((norm_pow_le z k).trans (pow_le_pow_left₀ (norm_nonneg _) hz k)) _))
    (norm_nonneg _)

theorem test_tolerance (R r K D : ℝ) (k : ℕ) (hk : 0 < K) (hd : D < 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 ≤ t → t < η →
      let w := r⁻¹ * (cost R k * t)
      w * (2+w) < (1-D)/(4*K) := by
  let w := fun t => r⁻¹ * (cost R k * t)
  have hc : ContinuousAt (fun t => w t * (2+w t)) 0 := by unfold w; fun_prop
  have lt : w 0 * (2+w 0) < (1-D)/(4*K) := by
    simp only [w,mul_zero,zero_mul]
    exact div_pos (sub_pos.mpr hd) (by positivity)
  obtain ⟨η,he,h⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (gt_mem_nhds lt))
  exact ⟨η,he,fun t ht ht' => h (y := t) (by rwa [dist_zero_right,Real.norm_of_nonneg ht])⟩

#print axioms strict_test
#print axioms test_tolerance
end Recut
