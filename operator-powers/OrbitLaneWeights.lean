import OrbitLanePartition

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Finset Module OrbitField
variable {E I J X : Type} [PseudoMetricSpace E] [Fintype X]

theorem weighted_field {v : E → X → ℂ} (hv : BoundedField v)
    {g : E → ℝ} (hg : Regular g) : BoundedField (fun x => g x • v x) := by
  obtain ⟨A,ha,a⟩ := hg
  obtain ⟨D,hd,b⟩ := hv
  refine ⟨2*A*D,by positivity,?_,?_⟩
  · intro x
    rw [norm_smul]
    exact (mul_le_mul (a.1 x) (b.1 x) (norm_nonneg _) ha).trans (by nlinarith)
  intro x y
  rw [show g x • v x - g y • v y = g x • (v x - v y) + (g x - g y) • v y by
    rw [smul_sub,sub_smul,sub_add_sub_cancel]]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  apply (add_le_add (mul_le_mul (a.1 x) (b.2 x y) (norm_nonneg _) ha)
    (mul_le_mul (a.2 x y) (b.1 y) (norm_nonneg _) (by positivity))).trans
  exact le_of_eq (by ring)

theorem continuous_norm {z : E → X → ℂ} (hz : BoundedField z) :
    Continuous (fun x => ‖z x‖) := by
  obtain ⟨M,hm,_,l⟩ := hz
  have h : LipschitzWith ⟨M,hm⟩ z :=
    LipschitzWith.of_dist_le_mul (fun x y => by rw [dist_eq_norm]; exact l x y)
  exact h.continuous.norm

theorem weight_cover [DecidableEq J] (s : Finset I) (q : I → Rule J)
    (u : J → E → X → ℂ) (hu : ∀ a, BoundedField (u a))
    {K : Set E} (hc : IsCompact K)
    (ok : ∀ x ∈ K, ∃ i ∈ s, ∀ a ∈ team (q i), u a x ≠ 0) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ w : I → E → ℝ,
      (∀ i, Regular (w i)) ∧ (∀ x ∈ K, ∑ i ∈ s, w i x = 1) ∧
      ∀ i x, w i x ≠ 0 → ∀ a ∈ team (q i), τ ≤ ‖u a x‖ := by
  let g (a : J) (x : E) := ‖u a x‖
  have pos : ∀ x ∈ K, ∃ i ∈ s, ∀ a ∈ team (q i), 0 < g a x := by
    intro x hx
    obtain ⟨i,hi,h⟩ := ok x hx
    exact ⟨i,hi,fun a ha => norm_pos_iff.mpr (h a ha)⟩
  obtain ⟨τ,hτ,cov⟩ := cover_threshold s q g (fun a => continuous_norm (hu a)) hc pos
  obtain ⟨w,hw,off,total⟩ := split_weights s (fun i => gate (team (q i)) g τ)
    (fun _ => gate_regular _ _ (fun a => norm_field (hu a)) hτ)
  refine ⟨τ,hτ,w,hw,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,h⟩ := cov x hx
    exact total x ⟨i,hi,gate_on _ _ hτ x h⟩
  intro i x hx a ha
  have h := gate_active _ g hτ x (fun e => hx (off i x e)) a ha
  simpa only [g,norm_norm] using h

#print axioms weighted_field
#print axioms continuous_norm
#print axioms weight_cover
end OrbitRows.Splice.Geo
