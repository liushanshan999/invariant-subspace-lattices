import OrbitGaugePair
import OrbitGrowthComplete

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Assembly
open OrbitSeq Build OrbitInsert Module

variable {X Y Z W : Type}

theorem append_power [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
    {L : Op Z} {R : Op W} {k : ℕ} {b : ℝ}
    (hl : Good (L^k) b) (hr : Good (R^k) b) : Good ((paired L R)^k) b := by
  rw [paired_power]
  simpa only [max_self] using paired_good hl hr

theorem append_head (e : ((X ⊕ X) ⊕ Z) ≃ Y) (W : Type) (x : X → ℂ) :
    Carry.oldAt (appendBlock e W) x = includeOld Y W (Carry.oldAt e x) :=
  Carry.embed_append e W _

theorem first_head (Z : Type) (x : X → ℂ) :
    Carry.oldAt (Equiv.refl ((X ⊕ X) ⊕ Z)) x = includeOld _ Z (includeOld X X x) := rfl

/-- `c` comes from the original interpolation, `k` from the final
affine return. The common degree of the new chains is `(n+2)*k`. -/
structure Params where
  c : ℕ
  n : ℕ
  k : ℕ
  ρ : ℂ
  θ : ℂ

def Params.next (p : Params) := (p.n+2)*p.k

section Shape
variable (J K X : Type) (d B m : ℕ) (p : Params)

abbrev Last := Fresh (J ⊕ K) (Growth.depth d p.c B m) (p.n+2) p.k
abbrev New := Growth.Space J K X d p.c B m ⊕ Last J K d B m p
abbrev Tail := (((Growth.Track J d p.c ⊕ Bank J (d*p.c) B) ⊕
  K × Fin (Length (d*p.c) B)) ⊕ Slots (J ⊕ K) m (Length (d*p.c) B)) ⊕ Last J K d B m p

def e : ((X ⊕ X) ⊕ Tail J K d B m p) ≃ New J K X d B m p :=
  appendBlock (appendBlock (appendBlock (appendBlock
    (Equiv.refl ((X ⊕ X) ⊕ Growth.Track J d p.c)) _) _) _) _

def H (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0) :
    (New J K X d B m p → ℂ) ≃ₗ[ℂ] (New J K X d B m p → ℂ) :=
  Carry.extendChart (Carry.extendChart (Carry.extendChart (Carry.extendChart
    (Carry.extendChart (physicalChange G ha) _) _) _) _) _

def V (f : Op (X ⊕ X)) : Op (Growth.Space J K X d p.c B m) :=
  paired (paired (paired (paired f 0) 0) 0) 0

def pad (f : Op (X ⊕ X)) : Op (New J K X d B m p) :=
  paired (V J K X d B m p f) 0

variable [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

def lead := refTail (J × Bool) d d p.c (fun j => d-j) p.ρ
def last : Op (Last J K d B m p) :=
  refTail (J ⊕ K) (Growth.depth d p.c B m) (p.n+2) p.k
    (fun _ => Growth.depth d p.c B m) p.θ

def L : Op (Tail J K d B m p) :=
  paired (paired (paired (paired (lead J d p) 0) 0) 0) (last J K d B m p)

end Shape

#print axioms append_power
#print axioms append_head
#print axioms first_head
end OrbitRows.Splice.Geo.Assembly
