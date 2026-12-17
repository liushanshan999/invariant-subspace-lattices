import OrbitWriterAdvanceStep

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Writer
open OrbitSeq OrbitClosed Module OrbitInsert Build Carry
attribute [local instance] dockDec writerDec sideEq
variable {J X P : Type} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    [SemilatticeSup P] [OrderBot P] {d c B m : ℕ} {b : Basis (J × Fin d) ℂ (X → ℂ)}
    {G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)} {a : ℂ} {ha : a ≠ 0}
    {β : ℝ} {q : Fin m → Rule J}
    {u : Basis (J × Fin (Length (d*c) B)) ℂ (Dock J (X ⊕ X) d c B → ℂ)}
    {len : B+2*(d*c-1)+(d*c+2) = Length (d*c) B}
    {s t : ℂ}

theorem fix_of_read
    (l : J ↪ P) (p : Basis (J × Fin (sizeOfStep d c B m)) ℂ (Y J X d c B m → ℂ))
    (small : SmallRead u len q t (readEnd b (doubleBasis b (physical G ha)) c B)
      G.toLinearMap s β) (hb : 0 ≤ β)
    (I : Idl P) (k : Bool)
    (image : (sectionOf l p I).map
      (back b (doubleBasis b (physical G ha)) u len q s t (marks l I) k) = sectionOf l b I) :
    ∃ E, Repair.Control G.toLinearMap (H G ha c B m J d) E (β/2) ∧
      (∀ x, E (oldAt (route J X d c B m) x) = 0) ∧
      (sectionOf l p I).map (F b G ha c B m k + E) ≤ sectionOf l b I := by
  let H₀ := extendChart (extendChart (physicalChange G ha) (Extra (J × Bool) d c))
    (Bank J (d*c) B)
  have ports := Repair.writer small hb H₀
  refine ⟨back b (doubleBasis b (physical G ha)) u len q s t (marks l I) k -
    F b G ha c B m k,ports.ctrl (marks l I) k,?_,?_⟩
  · intro x
    rw [← route_old b G ha c B m]
    exact ports.skip (marks l I) k x
  rw [add_comm,sub_add_cancel,image]

#print axioms fix_of_read
#check @fix_of_read
end OrbitRows.Splice.Geo.Writer
