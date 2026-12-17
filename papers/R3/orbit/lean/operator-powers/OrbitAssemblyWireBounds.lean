import OrbitAssemblyWire

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Assembly
open Build OrbitInsert Module
attribute [local instance] Growth.dockEq Growth.stepEq Growth.spaceEq tailEq newEq

variable {J K X : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X] {d : ℕ}
    (b : Basis (J × Fin d) ℂ (X → ℂ)) {T : Op X} (ht : Extends b T)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)

theorem change (J K : Type) [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (d B m : ℕ) (p : Params) {C : ℝ} (h : Carry.Chart (physicalChange G ha) C) :
    Carry.Chart (H J K X d B m p G ha) C :=
  ((((h.pad (Growth.Track J d p.c)).pad (Bank J (d*p.c) B)).pad
    (K × Fin (Length (d*p.c) B))).pad (Slots (J ⊕ K) m (Length (d*p.c) B))).pad
      (Last J K d B m p)

theorem copies (K : Type) [Fintype K] [DecidableEq K] (B m : ℕ) (p : Params) :
    Carry.Copies G (H J K X d B m p G ha).toLinearMap
      (D b ht G ha K B m p) (D' b ht G ha K B m p) :=
  (((((Carry.copies b G ha ht).pad (Growth.Track J d p.c)).pad (Bank J (d*p.c) B)).pad
    (K × Fin (Length (d*p.c) B))).pad (Slots (J ⊕ K) m (Length (d*p.c) B))).pad
      (Last J K d B m p)

#print axioms change
#print axioms copies
end OrbitRows.Splice.Geo.Assembly
