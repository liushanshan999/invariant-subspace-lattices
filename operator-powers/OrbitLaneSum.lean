import OrbitLaneOutput

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Finset Module OrbitField
variable {E I X Y J : Type} [PseudoMetricSpace E] [Fintype X] [Fintype Y]

theorem sum_budget (s : Finset I) (u : I → E → Y → ℂ) (M : I → ℝ)
    (h : ∀ i ∈ s, TinyVector (u i) (M i)) :
    TinyVector (fun x => ∑ i ∈ s, u i x) (∑ i ∈ s, M i) := by
  constructor
  · intro x
    exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => (h i hi).1 x)
  intro x y
  rw [← sum_sub_distrib,sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => (h i hi).2 x y)

theorem relax {v : E → Y → ℂ} {A D : ℝ} (h : TinyVector v A) (le : A ≤ D) :
    TinyVector v D :=
  ⟨fun x => (h.1 x).trans le,fun x y => (h.2 x y).trans
    (mul_le_mul_of_nonneg_right le dist_nonneg)⟩

omit [Fintype X] in
theorem assemble {d B : ℕ} (s : Finset I) (b : Basis (J × Fin d) ℂ (Y → ℂ))
    (T : Op Y) (z : E → Y → ℂ) (v : E → X → ℂ)
    (P : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (w : I → E → X → ℂ)
    (total : ∀ x, ∑ i ∈ s, w i x = v x) (off : ∀ i x, v x = 0 → w i x = 0)
    (M : I → ℝ) {ε δ : ℝ} (he : 0 < ε)
    (h : ∀ i ∈ s, ∃ U : E → Act Y, Action b T B U ∧ (∀ x, w i x = 0 → U x = 0) ∧
      TinyVector (fun x => P (w i x) - U x (z x)) (ε/(1+s.card) + δ*M i)) :
    ∃ U : E → Act Y, Action b T B U ∧ (∀ x, v x = 0 → U x = 0) ∧
      TinyVector (fun x => P (v x) - U x (z x)) (ε + δ * ∑ i ∈ s, M i) := by
  choose! U hu zero e using h
  refine ⟨fun x => ∑ i ∈ s, U i x,action_sum s U hu,?_,?_⟩
  · intro x hx
    exact sum_eq_zero fun i hi => zero i hi x (off i x hx)
  have cost : ∑ i ∈ s, (ε/(1+s.card) + δ*M i) ≤ ε + δ * ∑ i ∈ s, M i := by
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    refine add_le_add ?_ le_rfl
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have est := relax (sum_budget s (fun i x => P (w i x) - U i x (z x)) _ e) cost
  simpa only [sum_sub_distrib,← map_sum,total,ContinuousLinearMap.sum_apply] using est

#print axioms sum_budget
#print axioms relax
#print axioms assemble
end OrbitRows.Splice.Geo
