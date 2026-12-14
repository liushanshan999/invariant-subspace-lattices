import OrbitGrowthProject

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Growth
open Module Build OrbitInsert Filter Topology
variable {J X : Type} [Fintype J] [DecidableEq J] [DecidableEq X] {d c : ℕ}

theorem strip_colours (b : Basis (J × Fin d) ℂ (X → ℂ)) (A B ρ : ℂ)
    (n : ℕ) {g u : ℝ} (hg : 0 < g) (hr : 1 < ‖ρ‖) (hc : d+2 < c) (hu : 0 < u)
    (I : Finset J) :
    let W := geometric b A B ρ n hg hr hc hu
    (colours b I 0).map (includeOld X _) ≤ colours (strip W) I 0 ∧
    (colours (strip W) I 0).map (crop X _) = colours b I 0 := by
  intro W
  have incl := pass_colours b (strip W) _ (strip_include b A B ρ n hg hr hc hu) I
  refine ⟨incl,le_antisymm (pass_colours (strip W) b _
    (strip_crop b A B ρ n hg hr hc hu) I) ?_⟩
  intro v hv
  exact ⟨_,incl ⟨v,hv,rfl⟩,rfl⟩

theorem slow_weight (d : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ ρ : ℂ, 1 < ‖ρ‖ ∧ ‖ρ‖ ≤ 1+η ∧ ‖ρ‖^d ≤ 2 := by
  have id1 : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have pos : ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,hu,hp⟩ := (pos.and ((id1.eventually
    (gt_mem_nhds (show (1:ℝ) < 1+η by linarith))).and
    ((id1.pow d).eventually (gt_mem_nhds (show (1:ℝ)^d < 2 by simp))))).exists
  refine ⟨x,?_⟩
  rw [Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ x)]
  exact ⟨hx,le_of_lt hu,le_of_lt hp⟩

#print axioms strip_colours
#print axioms slow_weight
end OrbitRows.Splice.Geo.Growth
