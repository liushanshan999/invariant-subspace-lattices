import CStarWeight
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact

set_option autoImplicit false
noncomputable section
namespace CStarRamp
open Set Filter Topology
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Near a positive parameter `t`, one finite weight chosen at `t/2`
works throughout a neighborhood. The admissible weights form a convex set. -/
theorem continuous_weight (a : A) (hr : spectralRadius ℂ a = 0) :
    ∃ y : ℝ → A, ContinuousOn y (Ioi 0) ∧
      ∀ t : ℝ, 0 < t → 1 ≤ y t ∧ star a * y t * a ≤ (t^2) • y t := by
  let X := Ioi (0 : ℝ)
  let W : X → Set A := fun t => {y | 1 ≤ y ∧ star a * y * a ≤ (t.val^2) • y}
  have cv (t : X) : Convex ℝ (W t) := by
    intro x hx y hy p q hp hq he
    constructor
    · calc
        1 = p • (1 : A) + q • (1 : A) := by rw [← add_smul, he, one_smul]
        _ ≤ _ := add_le_add (smul_le_smul_of_nonneg_left hx.1 hp)
          (smul_le_smul_of_nonneg_left hy.1 hq)
    · rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
        smul_mul_assoc, smul_add, smul_comm (t.val ^ 2) p, smul_comm (t.val ^ 2) q]
      exact add_le_add (smul_le_smul_of_nonneg_left hx.2 hp)
        (smul_le_smul_of_nonneg_left hy.2 hq)
  have loc (t : X) : ∃ c : A, ∀ᶠ u in 𝓝 t, c ∈ W u := by
    have ht : 0 < t.val := t.property
    obtain ⟨y, hy, h⟩ := weight a _ (half_pos ht) (hr.trans_lt (ENNReal.ofReal_pos.mpr (half_pos ht)))
    refine ⟨y, ?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (lt_mem_nhds (half_lt_self ht))] with u hu
    exact ⟨hy, h.trans (smul_le_smul_of_nonneg_right
      (pow_le_pow_left₀ (half_pos ht).le (le_of_lt hu) 2) (zero_le_one.trans hy))⟩
  obtain ⟨f, hf⟩ := exists_continuous_forall_mem_convex_of_local_const cv loc
  let y := fun t : ℝ => if ht : 0 < t then f ⟨t, ht⟩ else 1
  refine ⟨y, continuousOn_iff_continuous_restrict.mpr ?_, fun t ht => ?_⟩
  · have eq : X.restrict y = f := by
      funext t
      exact dif_pos t.property
    rw [show Ioi (0 : ℝ) = X from rfl, eq]
    exact f.continuous
  · rw [show y t = f ⟨t,ht⟩ from dif_pos ht]
    exact hf ⟨t,ht⟩

#print axioms continuous_weight
end CStarRamp
