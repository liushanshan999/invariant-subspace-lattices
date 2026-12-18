import OrbitGrowthStep
import OrbitGeoRetract

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Growth
open Module Build OrbitInsert Submodule
variable {J K X Y : Type} {d l m : ℕ}
    [Fintype K] (b : Basis (J × Fin d) ℂ (X → ℂ))
    (u : Basis (J × Fin l) ℂ (Y → ℂ))
    (p : Basis ((J ⊕ K) × Fin l) ℂ (Y ⊕ K × Fin l → ℂ))
    (same : ∀ a k, tail p a k = tail (lifted K u) a k)

include same in
theorem read (I : Finset (J ⊕ K)) (A : Finset J)
    (h : ∀ a, Sum.inl a ∈ I ↔ a ∈ A) (R : (Y → ℂ) →ₗ[ℂ] (X → ℂ))
    (hr : ∀ a, (tail u a 0).map R ≤ tail b a 0) :
    (colours p I 0).map (R.comp (crop Y _)) ≤ colours b A 0 := by
  have le : colours p I 0 ≤ colours (lifted K u) I 0 := by
    apply colours_le
    intro a ha
    rw [same]
    exact colour_le _ ha _
  rintro _ ⟨x,hx,rfl⟩
  exact pass_colours u b R hr A ⟨_,read_colours K u I A h 0 ⟨x,le hx,rfl⟩,rfl⟩

include same in
theorem enter (P : (X → ℂ) →ₗ[ℂ] (Y → ℂ))
    (hp : ∀ a, (tail b a 0).map P ≤ tail u a 0) (a : J) :
    (tail b a 0).map ((includeOld Y (K × Fin l)).comp P) ≤ tail p (.inl a) 0 := by
  rw [same,← old_tail,Submodule.map_comp]
  exact Submodule.map_mono (hp a)

def incoming (K : Type) (l : ℕ) (P : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) :=
  (includeOld Y (K × Fin l)).comp P

def outgoing (K : Type) (l : ℕ) (R : (Y → ℂ) →ₗ[ℂ] (X → ℂ)) :=
  R.comp (crop Y (K × Fin l))

omit [Fintype K] in
theorem return_old (R : (Y → ℂ) →ₗ[ℂ] (X → ℂ))
    (P : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (x : X → ℂ) :
    outgoing K l R (incoming K l P x) = R (P x) := rfl

#print axioms read
#print axioms enter
#print axioms return_old
end OrbitRows.Splice.Geo.Growth
