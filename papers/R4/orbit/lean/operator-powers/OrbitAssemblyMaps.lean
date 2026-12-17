import OrbitAssemblyLift

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Assembly
open Build OrbitInsert Module Finset
variable {J X : Type} {d : ℕ} [Fintype J]
    (b : Basis (J × Fin d) ℂ (X → ℂ)) {T : Op X} (ht : Extends b T)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)
    (K : Type) (B m : ℕ) (p : Params)

def lower (J : Type) [Fintype J] := Fintype.card (J × Bool)

def D (f : Bool → Op X) : Op (New J K X d B m p) :=
  pad J K X d B m p (Carry.physCopy b G ha ht f)

def D' (f : Bool → Op X) : Op (New J K X d B m p) :=
  pad J K X d B m p (Carry.auxCopy b G ha ht f)

theorem subtract {W : (Bool → Op X) → Op (X ⊕ X)} (h : Subtracts W)
    (J K : Type) (d B m : ℕ) (p : Params) :
    Subtracts (fun f => V J K X d B m p (W f)) :=
  (((h.append _).append _).append _).append _

theorem sub :
    Subtracts (fun f => V J K X d B m p (Carry.physCopy b G ha ht f)) :=
  subtract (Carry.delta_sub _) J K d B m p

theorem sub' :
    Subtracts (fun f => V J K X d B m p (Carry.auxCopy b G ha ht f)) :=
  subtract (Carry.delta_sub _) J K d B m p

def preH : Op (Growth.Space J K X d p.c B m) :=
  paired (paired (paired (paired (physicalChange G ha).toLinearMap LinearMap.id)
    LinearMap.id) LinearMap.id) LinearMap.id

omit [Fintype J] in
theorem H_map :
    (H J K X d B m p G ha).toLinearMap =
      paired (preH (J := J) (d := d) G ha K B m p) LinearMap.id := rfl

#print axioms subtract
#print axioms sub
#print axioms sub'
#print axioms H_map
end OrbitRows.Splice.Geo.Assembly
