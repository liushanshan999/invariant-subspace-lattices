import OrbitLaneOutput

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Finset Filter Topology
variable {J E I : Type} [DecidableEq J] [PseudoMetricSpace E]

/-- Compactness needs only a pointwise choice. Neither a continuous
choice of a rule nor a fixed set of active colours is required. -/
theorem cover_threshold (s : Finset I) (q : I → Rule J) (g : J → E → ℝ)
    (hg : ∀ a, Continuous (g a)) {K : Set E} (hc : IsCompact K)
    (ok : ∀ x ∈ K, ∃ i ∈ s, ∀ a ∈ team (q i), 0 < g a x) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ x ∈ K, ∃ i ∈ s, ∀ a ∈ team (q i), 2*τ ≤ g a x := by
  let U (t : Set.Ioi (0 : ℝ)) := {x | ∃ i ∈ s, ∀ a ∈ team (q i), t.val < g a x}
  have ho : ∀ t, IsOpen (U t) := by
    intro t
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨i,hi,h⟩
    have good : ∀ᶠ y in 𝓝 x, ∀ a ∈ team (q i), t.val < g a y :=
      (eventually_all_finset _).mpr fun a ha =>
        (hg a).continuousAt.eventually (lt_mem_nhds (h a ha))
    exact good.mono fun _ hy => ⟨i,hi,hy⟩
  have sub : K ⊆ ⋃ t, U t := by
    intro x hx
    obtain ⟨i,hi,e⟩ := ok x hx
    obtain ⟨a,ha,h⟩ := exists_min_image (team (q i)) (fun a => g a x)
      ⟨(q i).root,mem_insert_self _ _⟩
    exact Set.mem_iUnion.mpr ⟨⟨g a x/2,half_pos (e a ha)⟩,i,hi,
      fun j hj => (half_lt_self (e a ha)).trans_le (h j hj)⟩
  have dir : Directed (· ⊆ ·) U := by
    intro u v
    refine ⟨⟨min u.val v.val,show 0 < min u.val v.val from lt_min u.property v.property⟩,?_,?_⟩
    · rintro x ⟨i,hi,h⟩
      exact ⟨i,hi,fun a ha => (min_le_left _ _).trans_lt (h a ha)⟩
    rintro x ⟨i,hi,h⟩
    exact ⟨i,hi,fun a ha => (min_le_right _ _).trans_lt (h a ha)⟩
  obtain ⟨t,ht⟩ := hc.elim_directed_cover U ho sub dir
  refine ⟨t.val/2,half_pos t.property,?_⟩
  intro x hx
  obtain ⟨i,hi,h⟩ := ht hx
  rw [show 2*(t.val/2) = t.val by ring]
  exact ⟨i,hi,fun a ha => (h a ha).le⟩

#print axioms cover_threshold
end OrbitRows.Splice.Geo
