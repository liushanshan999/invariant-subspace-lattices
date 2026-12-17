import OrbitLaneAction

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Finset Module Build OrbitField
variable {J X Y E : Type} [DecidableEq J] [Fintype X] [Fintype Y] [Nonempty Y]
    [PseudoMetricSpace E] {d k B H : ℕ}
    (p : Basis (J × Fin d) ℂ (Y → ℂ)) (T : Op Y) (ht : Extends p T)
    (hk : k < d) (hn : B + 2*k ≤ H) (F : (Y → ℂ) →ₗ[ℂ] (X → ℂ))
    (kill : ∀ a, ∀ u ∈ tail p a 0, F ((T^(k+1)) u) = 0)
    (z : E → Y → ℂ) (v : E → X → ℂ) (hz : BoundedField z) (hv : BoundedField v)
    {τ ε : ℝ} (hτ : 0 < τ) (he : 0 < ε)

include ht hk hn kill hz hv hτ he in
theorem write_piece (a : J) (D : (X → ℂ) →ₗ[ℂ] (Y → ℂ))
    (inside : LinearMap.range D ≤ tail p a 0)
    (sep : ∀ x, v x ≠ 0 → τ ≤ ‖F (proj p a (z x))‖) :
    ∃ U : E → Act Y, Action p T B U ∧ (∀ x, v x = 0 → U x = 0) ∧
      TinyVector (fun x => (T^H) (D (v x)) - U x (z x)) ε := by
  obtain ⟨U,hu,off,pol,err⟩ := write_lane p T ht a hk F (kill a) _ _
    (field_map (proj p a) hz) (field_map D hv) (fun x => proj_mem p a (z x))
    (fun x => inside ⟨v x,rfl⟩) hn hτ he
    (fun x h => sep x fun e => h (by rw [e,map_zero]))
  refine ⟨fun x => localize p a (U x),localized ht a hu pol,?_,err⟩
  intro x hx
  have eq := off x (by rw [hx,map_zero])
  simp [localize,eq]

include ht hk hn kill hz hv hτ he in
theorem write_relation (s : Finset J) (D : J → (X → ℂ) →ₗ[ℂ] (Y → ℂ))
    (inside : ∀ a, LinearMap.range (D a) ≤ tail p a 0)
    (sep : ∀ a ∈ s, ∀ x, v x ≠ 0 → τ ≤ ‖F (proj p a (z x))‖) :
    ∃ U : E → Act Y, Action p T B U ∧ (∀ x, v x = 0 → U x = 0) ∧
      TinyVector (fun x => (T^H) (∑ a ∈ s, D a (v x)) - U x (z x)) ε := by
  have small : 0 < ε / (1 + (s.card : ℝ)) := by positivity
  have piece := fun a ha => write_piece p T ht hk hn F kill z v hz hv hτ small
    a (D a) (inside a) (sep a ha)
  choose! U hu off err using piece
  refine ⟨fun x => ∑ a ∈ s, U a x,action_sum s U hu,?_,?_⟩
  · intro x hx
    exact sum_eq_zero fun a ha => off a ha x hx
  have h := sum_fields s (fun a x => (T^H) (D a (v x)) - U a x (z x)) he err
  simpa only [map_sum,ContinuousLinearMap.sum_apply,sum_sub_distrib] using h

#print axioms write_piece
#print axioms write_relation
#check @write_relation
end OrbitRows.Splice.Geo
