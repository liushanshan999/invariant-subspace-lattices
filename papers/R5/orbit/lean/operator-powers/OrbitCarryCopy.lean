import OrbitCarryEstimate
import OrbitPhysical

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open Module Build OrbitInsert
variable {J X Y Z : Type} {d : ℕ} {b : Basis (J × Fin d) ℂ (X → ℂ)}
    {T : Op X} {C V : Op Y}

theorem delta_sub [Fintype J] (p : Ports b T C V) (f g : Bool → Op X) :
    p.delta (f-g) = p.delta f - p.delta g := by
  apply LinearMap.ext
  intro x
  simp only [Ports.delta,LinearMap.add_apply,LinearMap.comp_apply,Pi.sub_apply,
    LinearMap.sub_apply,map_sub,sub_add_sub_comm]

variable (b) [Fintype J] (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)
    (ht : Extends b T)

def physCopy := (fromBasis b (doubleBasis b (physical G ha)) T (paired T (G.conj T))
  ht (physical_extends b G ha ht)).delta

def auxCopy := (fromBasis b (doubleBasis b (auxiliary G ha)) T
  (paired (G.conj T) (G.conj T)) ht (auxiliary_extends b G ha ht)).delta

theorem copy_commutes (f : Bool → Op X) (z : X ⊕ X → ℂ) :
    physicalChange G ha (physCopy b G ha ht f z) =
      auxCopy b G ha ht f (physicalChange G ha z) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (physical G ha).surjective z
  rw [physCopy,auxCopy,double_delta_at,physical_change_slots,physical_change_slots,double_delta_at]

theorem aux_copy_eq (f : Bool → Op X) :
    auxCopy b G ha ht f = paired (G.conj (f true)) (G.conj (f false)) := by
  apply LinearMap.ext
  intro z
  obtain ⟨⟨u,v⟩,rfl⟩ := (auxiliary G ha).surjective z
  rw [auxCopy,double_delta_at]
  change Sum.elim (G (f true v)) (a • G (f false u)) =
    Sum.elim (G.conj (f true) (G v)) (G.conj (f false) (a • G u))
  rw [map_smul,LinearEquiv.conj_apply_apply,LinearEquiv.conj_apply_apply,
    G.symm_apply_apply,G.symm_apply_apply]

structure Copies [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) (H : Op Y)
    (D D' : (Bool → Op X) → Op Y) : Prop where
  sub : ∀ f g, D (f-g) = D f - D g
  sub' : ∀ f g, D' (f-g) = D' f - D' g
  chart : ∀ f z, H (D f z) = D' f (H z)
  aux : ∀ f M, 0 ≤ M → (∀ k, Good (G.conj (f k)) M) → Good (D' f) M

variable [Fintype X] [DecidableEq X]

theorem copies : Copies G (physicalChange G ha).toLinearMap
    (physCopy b G ha ht) (auxCopy b G ha ht) := by
  refine ⟨delta_sub _,delta_sub _,copy_commutes b G ha ht,?_⟩
  intro f M _ h
  rw [aux_copy_eq]
  simpa only [max_self] using paired_good (h true) (h false)

variable [Fintype Y] [DecidableEq Y] (Z : Type) [Fintype Z] [DecidableEq Z]
    {G} {H : Op Y} {D D' : (Bool → Op X) → Op Y}

omit [Fintype J] in
theorem Copies.pad (h : Copies G H D D') :
    Copies G (paired H (LinearMap.id : Op Z))
      (fun f => paired (D f) 0) (fun f => paired (D' f) 0) := by
  refine ⟨fun f g => by rw [h.sub,paired_sub,sub_self],
    fun f g => by rw [h.sub',paired_sub,sub_self],?_,?_⟩
  · intro f x
    funext i
    cases i with
    | inl i => exact congrFun (h.chart f (fun j => x (.inl j))) i
    | inr => rfl
  intro f M hm hf
  have zero : Good (0 : Op Z) M := by
    constructor <;> intro i <;> simpa [columns] using hm
  simpa only [max_self] using paired_good (h.aux f M hm hf) zero

#print axioms delta_sub
#print axioms copy_commutes
#print axioms aux_copy_eq
#print axioms copies
#print axioms Copies.pad
#check @Copies.pad
end OrbitRows.Splice.Geo.Carry
