import OrbitTwoEnds
import OrbitRefPowerShift

set_option autoImplicit false
noncomputable section
namespace OrbitInsert
open OrbitRows OrbitRows.Build Module
variable {J X Y Z : Type} {d : ℕ} [Fintype J]
    {b : Basis (J × Fin d) ℂ (X → ℂ)} {T : Op X} {D V : Op Y}

def crop (Y Z : Type) : (Y ⊕ Z → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun x y := x (.inl y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem paired_old (D : Op Y) (L : Op Z) (y : Y → ℂ) :
    paired D L (includeOld Y Z y) = includeOld Y Z (D y) := by
  change Sum.elim (D y) (L 0) = _
  rw [map_zero]
  rfl

theorem paired_zero (D : Op Y) (x : Y ⊕ Z → ℂ) :
    paired D (0 : Op Z) x = includeOld Y Z (D (crop Y Z x)) := rfl

def Ports.pad (p : Ports b T D V) (L : Op Z) :
    Ports b T (paired D L) (paired V 0) where
  put k := (includeOld Y Z).comp (p.put k)
  get k := (p.get k).comp (crop Y Z)
  step k x := by rw [LinearMap.comp_apply,LinearMap.comp_apply,paired_old,p.step]
  weight k a i := by
    rw [LinearMap.comp_apply,paired_old,paired_old,p.weight,map_smul]
  rest x := by
    rw [paired_zero]
    change includeOld Y Z (V (crop Y Z x -
      (p.put false (p.get false (crop Y Z x)) + p.put true (p.get true (crop Y Z x))))) = _
    rw [p.rest,map_zero]

theorem Ports.pad_delta (p : Ports b T D V) (L : Op Z) (U : Bool → Op X) :
    (p.pad L).delta U = paired (p.delta U) 0 := by
  apply LinearMap.ext
  intro x
  rw [paired_zero]
  simp only [Ports.delta,Ports.pad,LinearMap.add_apply,LinearMap.comp_apply,map_add]

#print axioms paired_old
#print axioms paired_zero
#print axioms Ports.pad_delta
end OrbitInsert
