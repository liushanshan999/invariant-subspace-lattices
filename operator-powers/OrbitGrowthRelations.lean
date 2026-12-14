import OrbitGrowthPorts
import OrbitGeoControl

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Growth
open Module Build OrbitInsert Submodule
variable {J K X Y : Type} {d l m : ℕ} [Fintype K] [Fintype J]
  [DecidableEq J] [DecidableEq K] [Fintype Y] [DecidableEq Y]
  (b : Basis (J × Fin d) ℂ (X → ℂ))
  (u : Basis (J × Fin l) ℂ (Y → ℂ))
  (p : Basis ((J ⊕ K) × Fin l) ℂ (Y ⊕ K × Fin l → ℂ))
  (same : ∀ a k, tail p a k = tail (lifted K u) a k)
  (q : Fin m → Rule (J ⊕ K)) (s t : ℂ) {η : ℂ} (he : η ≠ 0)

abbrev Deck (J K Y : Type) (l m : ℕ) :=
  (Y ⊕ K × Fin l) ⊕ Slots (J ⊕ K) m l

def push (J K : Type) (l m : ℕ) (P : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) :=
  (includeOld _ (Slots (J ⊕ K) m l)).comp (incoming K l P)

def pull (I : Finset (J ⊕ K)) (R : (Y → ℂ) →ₗ[ℂ] (X → ℂ)) :=
  (outgoing K l R).comp (retreat p (zero_add l) q s t I)

omit [DecidableEq Y] [Fintype Y] in
theorem inverse (I : Finset (J ⊕ K)) (R : (Y → ℂ) →ₗ[ℂ] (X → ℂ))
    (P : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (x : X → ℂ) :
    pull p q s t I R (push J K l m P x) = R (P x) := by
  rw [pull,push,LinearMap.comp_apply,LinearMap.comp_apply,retreat_old,return_old]

variable (w : Basis ((J ⊕ K) × Fin (l+m*l)) ℂ (Deck J K Y l m → ℂ))
    (tails : ∀ a j, tail w a j = tail (flatBasis (frame p (zero_add l) q s t he)) a j)

include same tails in
theorem preserve (P : (X → ℂ) →ₗ[ℂ] (Y → ℂ))
    (hp : ∀ a, (tail b a 0).map P ≤ tail u a 0) (a : J) :
    (tail b a 0).map (push J K l m P) ≤ tail w (.inl a) 0 := by
  rintro _ ⟨v,hv,rfl⟩
  exact keep_tail _ p _ (frame_main p (zero_add l) q s t he) w tails (.inl a) 0
    (enter b u p same P hp a ⟨v,hv,rfl⟩)

include same tails in
theorem retract (P : (X → ℂ) →ₗ[ℂ] (Y → ℂ))
    (hp : ∀ a, (tail b a 0).map P ≤ tail u a 0)
    (R : (Y → ℂ) →ₗ[ℂ] (X → ℂ))
    (hr : ∀ a, (tail u a 0).map R ≤ tail b a 0) (inv : ∀ x, R (P x) = x)
    (I : Finset (J ⊕ K)) (A : Finset J)
    (h : ∀ a, Sum.inl a ∈ I ↔ a ∈ A) (ok : Respects q I) :
    (colours b A 0).map (push J K l m P) ≤ colours w I 0 ∧
    (colours w I 0).map (pull p q s t I R) = colours b A 0 := by
  have inc : (colours b A 0).map (push J K l m P) ≤ colours w I 0 := by
    apply map_le_iff_le_comap.mpr
    apply colours_le
    intro a ha
    exact map_le_iff_le_comap.mp ((preserve b u p same q s t he w tails P hp a).trans
      (colour_le w ((h a).mpr ha) 0))
  refine ⟨inc,le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have ret := retreat_colours p (zero_add l) q s t he w tails I ok
    exact read b u p same I A h R hr ⟨_,ret ⟨x,hx,rfl⟩,rfl⟩
  intro v hv
  exact ⟨_,inc ⟨v,hv,rfl⟩,(inverse p q s t I R P v).trans (inv v)⟩

#print axioms inverse
#print axioms preserve
#print axioms retract
end OrbitRows.Splice.Geo.Growth
