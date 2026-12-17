import OrbitRepairGrowth
import OrbitRepairReturn
import OrbitAssemblyWire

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

theorem Step.retract (hb : 0 ≤ β) (labels : ∀ j, l (.inl j) = u j)
    (rules : CompleteRules (Set.range (marks l)) q) (I : Idl P) (k : Bool) :
    ∃ E, Repair.Control G.toLinearMap (H J K X d B m t.p G ha) E (β/2) ∧
      (∀ x, E (oldAt (e J K X d B m t.p) x) = 0) ∧
      (sectionOf l t.w I).map (F b G ha K B m t.p k + E) = sectionOf u b I := by
  let H₀ := extendChart (extendChart (physicalChange G ha) (Growth.Track J d t.p.c))
    (Bank J (d*t.p.c) B)
  obtain ⟨R,ports,_,images⟩ := Repair.ordinary t.returns hb H₀
  have trace (j : J) : Sum.inl j ∈ marks l I ↔ j ∈ marks u I := by
    rw [mark_iff,mark_iff,labels]
  refine ⟨R (marks l I) k - F b G ha K B m t.p k,ports.ctrl (marks l I) k,?_,?_⟩
  · intro x
    rw [← head b G ha K B m t.p x]
    exact ports.skip (marks l I) k x
  rw [add_comm,sub_add_cancel]
  exact images _ _ trace (rules.1 _ ⟨I,rfl⟩) k

theorem Step.fix (hb : 0 ≤ β) (labels : ∀ j, l (.inl j) = u j)
    (rules : CompleteRules (Set.range (marks l)) q) (I : Idl P) (k : Bool) :
    ∃ E, Repair.Control G.toLinearMap (H J K X d B m t.p G ha) E (β/2) ∧
      (∀ x, E (oldAt (e J K X d B m t.p) x) = 0) ∧
      (sectionOf l t.w I).map (F b G ha K B m t.p k + E) ≤ sectionOf u b I := by
  obtain ⟨E,h,skip,im⟩ := t.retract hb labels rules I k
  exact ⟨E,h,skip,im.le⟩

theorem Step.joins (labels : ∀ j, l (.inl j) = u j)
    (rules : CompleteRules (Set.range (marks l)) q)
    (j : J) (S : Finset (J ⊕ K)) (hs : S.Nonempty)
    (force : ∀ I : Idl P, (∀ k ∈ S, I.val (l k) = true) → I.val (u j) = true) :
    ∃ E : (X → ℂ) →ₗ[ℂ] (New J K X d B m t.p → ℂ), Bound (coeff E) ε ∧
      ∀ x ∈ tail b j 0, oldAt (e J K X d B m t.p) x + E x ∈ colours t.w S 0 := by
  apply t.relation rules j S hs
  rw [labels]
  exact force

#print axioms Step.retract
#print axioms Step.fix
#print axioms Step.joins
end OrbitRows.Splice.Geo.Assembly
