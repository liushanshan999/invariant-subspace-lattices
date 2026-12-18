import CStarRecutMap

set_option autoImplicit false
noncomputable section
namespace CStarRamp
open Set Filter Topology
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The weight prescribed at `2*s` is feasible already at `s`. The
strict slack at that one parameter makes local constant selection possible. -/
theorem anchored (a v : A) (hr : spectralRadius ℂ a = 0) {s : ℝ} (hs : 0 < s)
    (hv : 1 ≤ v) (hw : star a * v * a ≤ (s^2) • v) :
    ∃ y : ℝ → A, y (2*s) = v ∧ ContinuousOn y (Ioi 0) ∧
      ∀ t : ℝ, 0 < t → 1 ≤ y t ∧ star a * y t * a ≤ (t^2) • y t := by
  let X := Ioi (0 : ℝ)
  let W : X → Set A := fun t => {y | 1 ≤ y ∧ star a * y * a ≤ (t.val^2) • y ∧
    (t.val = 2*s → y = v)}
  have cv (t : X) : Convex ℝ (W t) := by
    intro x hx y hy p q hp hq he
    refine ⟨?_,?_,fun h => ?_⟩
    · calc
        1 = p • (1 : A) + q • (1 : A) := by rw [← add_smul, he, one_smul]
        _ ≤ _ := add_le_add (smul_le_smul_of_nonneg_left hx.1 hp)
          (smul_le_smul_of_nonneg_left hy.1 hq)
    · rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
        smul_mul_assoc, smul_add, smul_comm (t.val ^ 2) p, smul_comm (t.val ^ 2) q]
      exact add_le_add (smul_le_smul_of_nonneg_left hx.2.1 hp)
        (smul_le_smul_of_nonneg_left hy.2.1 hq)
    · rw [hx.2.2 h, hy.2.2 h, ← add_smul, he, one_smul]
  have loc (t : X) : ∃ c : A, ∀ᶠ u in 𝓝 t, c ∈ W u := by
    by_cases h : t.val = 2*s
    · refine ⟨v, ?_⟩
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (lt_mem_nhds (show s < t.val by linarith))] with u hu
      exact ⟨hv, hw.trans (smul_le_smul_of_nonneg_right
        (pow_le_pow_left₀ hs.le (le_of_lt hu) 2) (zero_le_one.trans hv)),fun _ => rfl⟩
    have ht : 0 < t.val := t.property
    obtain ⟨y, hy, w⟩ := weight a _ (half_pos ht) (hr.trans_lt (ENNReal.ofReal_pos.mpr (half_pos ht)))
    refine ⟨y, ?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (lt_mem_nhds (half_lt_self ht)),continuous_subtype_val.continuousAt.eventually
      (eventually_ne_nhds h)] with u hu hn
    exact ⟨hy, w.trans (smul_le_smul_of_nonneg_right
      (pow_le_pow_left₀ (half_pos ht).le (le_of_lt hu) 2) (zero_le_one.trans hy)),
      fun e => False.elim (hn e)⟩
  obtain ⟨f, hf⟩ := exists_continuous_forall_mem_convex_of_local_const cv loc
  let y := fun t : ℝ => if ht : 0 < t then f ⟨t, ht⟩ else 1
  have h2 : 0 < 2*s := by positivity
  refine ⟨y, ?_, continuousOn_iff_continuous_restrict.mpr ?_, fun t ht => ?_⟩
  · rw [show y (2*s) = f ⟨_,h2⟩ from dif_pos h2]
    exact (hf ⟨_,h2⟩).2.2 rfl
  · have eq : X.restrict y = f := by
      funext t
      exact dif_pos t.property
    rw [show Ioi (0 : ℝ) = X from rfl, eq]
    exact f.continuous
  · rw [show y t = f ⟨t,ht⟩ from dif_pos ht]
    exact ⟨(hf ⟨t,ht⟩).1, (hf ⟨t,ht⟩).2.1⟩

#print axioms anchored
end CStarRamp
