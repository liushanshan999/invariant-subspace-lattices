import OrbitGrowthBudget
import OrbitGeoOutput

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Growth
open Module Build OrbitInsert
variable {J K X Y : Type} {d c B m : ℕ}
  (b : Basis (J × Fin d) ℂ (X → ℂ))
  (f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ))

def both (c B : ℕ) := putEnd b f c B false + putEnd b f c B true

theorem fits {u : Basis (J × Fin (Length (d*c) B)) ℂ (Dock J Y d c B → ℂ)}
    (h : PortsFit b f u) : Fits b (both b f c B) (readEnd b f c B) u := by
  refine ⟨?_,fun k a => h.1 a k,?_⟩
  · rintro a _ ⟨x,hx,rfl⟩
    exact (tail u a 0).add_mem (h.2 a false ⟨x,hx,rfl⟩) (h.2 a true ⟨x,hx,rfl⟩)
  intro k x
  rw [both,LinearMap.add_apply,map_add,read_put,read_put]
  cases k <;> simp

theorem push_physical (K : Type) (c B m : ℕ) (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ))
    {a : ℂ} (ha : a ≠ 0) (x : X → ℂ) :
    let n := Length (d*c) B
    let f := doubleBasis b (physical G ha)
    push J K n m (both b f c B) x =
      includeOld _ _ (includeOld _ (K × Fin n)
        (includeOld _ (Bank J (d*c) B)
          (includeOld _ (Extra (J × Bool) d c) (includeOld X X x)))) := by
  intro n f
  rw [push,incoming,LinearMap.comp_apply,LinearMap.comp_apply,both,LinearMap.add_apply,
    putEnd,putEnd]
  simp only [LinearMap.comp_apply,← map_add,f,double_sum,physical_diagonal]

abbrev Space (J K X : Type) (d c B m : ℕ) :=
  Deck J K (Dock J (X ⊕ X) d c B) (Length (d*c) B) m

def depth (d c B m : ℕ) := Length (d*c) B + m * Length (d*c) B

theorem depth_lt (hd : 0 < d) (hc : d+2 < c) (B m : ℕ) :
    d < d*c ∧ d*c ≤ depth d c B m := by
  have lt : d < d*c := by
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < c by omega) hd
  exact ⟨lt,by unfold depth Length; omega⟩

#print axioms fits
#print axioms push_physical
#print axioms depth_lt
end OrbitRows.Splice.Geo.Growth
