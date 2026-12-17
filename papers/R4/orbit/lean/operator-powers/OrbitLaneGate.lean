import OrbitLaneOutput

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Finset OrbitField
variable {E J X : Type} [PseudoMetricSpace E] [Fintype X]

theorem norm_field {z : E → X → ℂ} (hz : BoundedField z) :
    Regular (fun x => ‖z x‖) := by
  obtain ⟨M,hm,s,l⟩ := hz
  refine ⟨M,hm,fun x => by simpa using s x,?_⟩
  intro x y
  rw [Real.norm_eq_abs]
  exact (abs_norm_sub_norm_le _ _).trans (l x y)

theorem regular_product (s : Finset J) (f : J → E → ℝ) (h : ∀ j, Regular (f j)) :
    Regular (fun x => ∏ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (OrbitField.const (E := E) (1:ℝ))
  | @insert j s hj ih =>
    simp only [prod_insert hj]
    exact (h j).mul ih

def gate (s : Finset J) (g : J → E → ℝ) (τ : ℝ) (x : E) : ℝ :=
  ∏ a ∈ s, (1 - cut τ (g a x))

theorem gate_regular (s : Finset J) (g : J → E → ℝ) (hg : ∀ j, Regular (g j))
    {τ : ℝ} (hτ : 0 < τ) : Regular (gate s g τ) := by
  apply regular_product s (fun a x => 1 - cut τ (g a x))
  intro a
  have one := OrbitField.const (E := E) (1:ℝ)
  exact one.sub (by simpa only [smul_eq_mul,mul_one] using (hg a).cut_mul one hτ)

omit [PseudoMetricSpace E] in
theorem gate_on (s : Finset J) (g : J → E → ℝ) {τ : ℝ} (hτ : 0 < τ) (x : E)
    (h : ∀ a ∈ s, 2*τ ≤ g a x) : gate s g τ x = 1 := by
  apply prod_eq_one
  intro a ha
  have hm : 2*τ ≤ ‖g a x‖ := (h a ha).trans (le_abs_self _)
  rw [cut_out hτ hm,sub_zero]

omit [PseudoMetricSpace E] in
theorem gate_active (s : Finset J) (g : J → E → ℝ) {τ : ℝ} (hτ : 0 < τ) (x : E)
    (h : gate s g τ x ≠ 0) : ∀ a ∈ s, τ ≤ ‖g a x‖ := by
  classical
  intro a ha
  by_contra! no
  apply h
  apply prod_eq_zero ha
  rw [cut_in hτ no.le,sub_self]

#print axioms norm_field
#print axioms regular_product
#print axioms gate_regular
#print axioms gate_on
#print axioms gate_active
end OrbitRows.Splice.Geo
