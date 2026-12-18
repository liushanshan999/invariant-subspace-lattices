import OrbitAssemblyComplete
import OrbitGaugePrepay

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Assembly
open Build OrbitInsert Module
variable {J X : Type} {d : ℕ}
    (b : Basis (J × Fin d) ℂ (X → ℂ)) {T : Op X} (ht : Extends b T)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)
    (K : Type) (B m : ℕ) (p : Params)

/-- These are the two uncorrected readers used in the return construction. -/
def F (k : Bool) : (New J K X d B m p → ℂ) →ₗ[ℂ] (X → ℂ) :=
  ((Growth.outgoing K (Length (d*p.c) B)
    (readEnd b (doubleBasis b (physical G ha)) p.c B k)).comp
      (crop _ (Slots (J ⊕ K) m (Length (d*p.c) B)))).comp (crop _ (Last J K d B m p))

variable [Fintype J]

theorem wire :
    Carry.Wiring (e J K X d B m p) G ha (H J K X d B m p G ha) (F b G ha K B m p)
      (D b ht G ha K B m p) (D' b ht G ha K B m p) :=
  ((((Carry.wiring G ha b ht (Growth.Track J d p.c)).pad (Bank J (d*p.c) B)).pad
    (K × Fin (Length (d*p.c) B))).pad (Slots (J ⊕ K) m (Length (d*p.c) B))).pad
      (Last J K d B m p)

variable [Fintype X] [Fintype K]

theorem readers {u : ℝ} (h : Carry.Readers (Carry.bare b G ha) u) :
    Carry.Readers (F b G ha K B m p) u :=
  ((((h.pad (Growth.Track J d p.c)).pad (Bank J (d*p.c) B)).pad
    (K × Fin (Length (d*p.c) B))).pad (Slots (J ⊕ K) m (Length (d*p.c) B))).pad
      (Last J K d B m p)

#print axioms wire
#print axioms readers
end OrbitRows.Splice.Geo.Assembly
