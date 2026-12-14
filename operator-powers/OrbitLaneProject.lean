import OrbitLaneBounds
import OrbitGeoWriter

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Finset Module Build OrbitField
variable {J X Y : Type} [DecidableEq J] {d n : ℕ}
    (b : Basis (J × Fin d) ℂ (X → ℂ))

def proj (a : J) : Op X :=
  b.constr ℂ (fun p => if p.1 = a then b p else 0)

theorem proj_basis (a j : J) (i : Fin d) :
    proj b a (b (j,i)) = if j = a then b (j,i) else 0 := by
  rw [proj,Basis.constr_basis]

theorem proj_mem (a : J) (v : X → ℂ) : proj b a v ∈ tail b a 0 := by
  have h : ⊤ ≤ (tail b a 0).comap (proj b a) := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,i⟩,rfl⟩
    change proj b a (b (j,i)) ∈ tail b a 0
    rw [proj_basis]
    split
    · subst j
      exact mem_tail b a i (Nat.zero_le _)
    exact Submodule.zero_mem _
  exact h (show v ∈ (⊤ : Submodule ℂ (X → ℂ)) from Submodule.mem_top)

theorem proj_tail (a j : J) (v : X → ℂ) (hv : v ∈ tail b j 0) :
    proj b a v = if j = a then v else 0 := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨i,_,rfl⟩ := h
    exact proj_basis b a j i
  | zero => simp
  | add u v _ _ hu hv => rw [map_add,hu,hv]; split <;> simp
  | smul t v _ h => rw [map_smul,h]; split <;> simp

theorem proj_read (p : Basis (J × Fin n) ℂ (Y → ℂ))
    (F : (Y → ℂ) →ₗ[ℂ] (X → ℂ))
    (hF : ∀ j, ∀ v ∈ tail p j 0, F v ∈ tail b j 0) (a : J) (v : Y → ℂ) :
    F (proj p a v) = proj b a (F v) := by
  suffices F.comp (proj p a) = (proj b a).comp F from LinearMap.congr_fun this v
  apply p.ext
  rintro ⟨j,i⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,proj_basis,
    proj_tail b a j _ (hF j _ (mem_tail p j i (Nat.zero_le _)))]
  split <;> simp

#print axioms proj_basis
#print axioms proj_mem
#print axioms proj_tail
#print axioms proj_read
end OrbitRows.Splice.Geo
