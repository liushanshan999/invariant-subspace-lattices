import OrbitGaugeDeliver
import OrbitGaugePrepay
import OrbitRepairWriter

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Writer
open OrbitSeq Module OrbitInsert Build Carry
attribute [local instance] dockDec writerDec

abbrev Y (J X : Type) (d c B m : ℕ) := Place J (X ⊕ X) d c B m

variable {J X : Type} {d : ℕ} (b : Basis (J × Fin d) ℂ (X → ℂ))
    {T : Op X} (ht : Extends b T)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0) (c B m : ℕ)

def H (J : Type) (d : ℕ) :
    (Y J X d c B m → ℂ) ≃ₗ[ℂ] (Y J X d c B m → ℂ) :=
  extendChart (extendChart (extendChart (physicalChange G ha) _) _) _

def F (k : Bool) : (Y J X d c B m → ℂ) →ₗ[ℂ] (X → ℂ) :=
  (readEnd b (doubleBasis b (physical G ha)) c B k).comp (crop _ _)

def pad (J : Type) (d : ℕ) (A : Op (X ⊕ X)) : Op (Y J X d c B m) :=
  paired (paired (paired A 0) 0) 0

variable [Fintype J]

def D (v : Bool → Op X) := pad c B m J d (physCopy b G ha ht v)
def D' (v : Bool → Op X) := pad c B m J d (auxCopy b G ha ht v)

theorem wire :
    Wiring (route J X d c B m) G ha (H G ha c B m J d)
      (F b G ha c B m) (D b ht G ha c B m) (D' b ht G ha c B m) :=
  ((wiring G ha b ht (Extra (J × Bool) d c)).pad (Bank J (d*c) B)).pad (Slots J m (d*c+2))

variable [Fintype X]

theorem readers {u : ℝ} (h : Readers (bare b G ha) u) :
    Readers (F b G ha c B m) u :=
  ((h.pad (Extra (J × Bool) d c)).pad (Bank J (d*c) B)).pad (Slots J m (d*c+2))

variable [DecidableEq J] [DecidableEq X]

theorem change (J : Type) [Fintype J] [DecidableEq J] (d : ℕ)
    {C : ℝ} (h : Chart (physicalChange G ha) C) :
    Chart (H G ha c B m J d) C :=
  ((h.pad (Extra (J × Bool) d c)).pad (Bank J (d*c) B)).pad (Slots J m (d*c+2))

theorem copy :
    Copies G (H G ha c B m J d).toLinearMap (D b ht G ha c B m) (D' b ht G ha c B m) :=
  physical_layer_copies ha G ht

#print axioms wire
#print axioms readers
#print axioms change
#print axioms copy
end OrbitRows.Splice.Geo.Writer
