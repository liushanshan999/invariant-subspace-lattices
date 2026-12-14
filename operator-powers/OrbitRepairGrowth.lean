import OrbitAssemblyStep
import OrbitLaneRules
import OrbitHeadTrace

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Assembly
open OrbitSeq OrbitClosed OrbitInsert Build Carry Module
attribute [local instance] Growth.dockEq Growth.stepEq Growth.spaceEq tailEq newEq
variable {J K X : Type} {d m : ℕ} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X]
    {b : Basis (J × Fin d) ℂ (X → ℂ)} {T : Op X} {ht : Extends b T}
    {G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)} {a : ℂ} {ha : a ≠ 0}
    {B : ℕ} {q : Fin m → Rule (J ⊕ K)} {α ω : ℂ} {M : ℕ}
    {r η ζ δ β ε : ℝ} (t : Step b T ht G ha B q α ω M r η ζ δ β ε)
    {P : Type} [SemilatticeSup P] [OrderBot P] {u : J ↪ P} {l : (J ⊕ K) ↪ P}

theorem Step.preserve (j : J) :
    (tail b j 0).map (oldAt (e J K X d B m t.p)) ≤ tail t.w (.inl j) 0 := by
  rintro _ ⟨v,hv,rfl⟩
  rw [← head b G ha K B m t.p v]
  exact t.returns.1 j ⟨v,hv,rfl⟩

theorem Step.sections (labels : ∀ j, l (.inl j) = u j) (I : Idl P) :
    (sectionOf u b I).map (oldAt (e J K X d B m t.p)) ≤ sectionOf l t.w I := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply colours_le
  intro j hj
  have mem : Sum.inl j ∈ marks l I := by
    rw [mark_iff,labels]
    exact (mark_iff _ _ _).mp hj
  exact Submodule.map_le_iff_le_comap.mp ((t.preserve j).trans (colour_le t.w mem 0))

/-- Rules are indexed by traces, but the forcing hypothesis quantifies
over the ideals themselves. The witness works on the whole pure tail. -/
theorem Step.relation (rules : CompleteRules (Set.range (marks l)) q)
    (j : J) (S : Finset (J ⊕ K)) (hs : S.Nonempty)
    (force : ∀ I : Idl P, (∀ k ∈ S, I.val (l k) = true) → I.val (l (.inl j)) = true) :
    ∃ E : (X → ℂ) →ₗ[ℂ] (New J K X d B m t.p → ℂ), Bound (coeff E) ε ∧
      ∀ x ∈ tail b j 0, oldAt (e J K X d B m t.p) x + E x ∈ colours t.w S 0 := by
  have row : ∃ i, (q i).src = Sum.inl j ∧ team (q i) = S := by
    apply rules.2 _ S hs
    rintro _ ⟨I,rfl⟩ sub
    exact (mark_iff _ _ _).mpr (force I (fun k hk => (mark_iff _ _ _).mp (sub hk)))
  obtain ⟨E,hE,_,hits⟩ := t.returns.2.1 j S row
  refine ⟨E,hE,?_⟩
  intro x hx
  rw [← head b G ha K B m t.p x]
  exact hits x hx

#print axioms Step.preserve
#print axioms Step.sections
#print axioms Step.relation
end OrbitRows.Splice.Geo.Assembly
