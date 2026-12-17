import OrbitPhysicalFrames

set_option autoImplicit false
noncomputable section
namespace OrbitInsert
open OrbitRows OrbitRows.Build Module
variable {J X : Type} {d : ℕ} (b : Basis (J × Fin d) ℂ (X → ℂ))
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0) {T : Op X}

theorem physical_action (U : Op X) (u v : X → ℂ) :
    paired U (G.conj U) (physical G ha (u,v)) = physical G ha (U u,U v) := by
  change Sum.elim (U v) (G.conj U (a • G (u-v))) =
    Sum.elim (U v) (a • G (U u-U v))
  rw [map_smul,LinearEquiv.conj_apply_apply,G.symm_apply_apply,map_sub U]

theorem auxiliary_action (U : Op X) (u v : X → ℂ) :
    paired (G.conj U) (G.conj U) (auxiliary G ha (u,v)) =
      auxiliary G ha (U u,U v) := by
  change Sum.elim (G.conj U (G v)) (G.conj U (a • G u)) = Sum.elim (G (U v)) (a • G (U u))
  rw [map_smul,LinearEquiv.conj_apply_apply,LinearEquiv.conj_apply_apply,
    G.symm_apply_apply,G.symm_apply_apply]

theorem physical_extends (ht : Extends b T) :
    Extends (doubleBasis b (physical G ha)) (paired T (G.conj T)) :=
  double_extends b _ ht (physical_action G ha T)

theorem auxiliary_extends (ht : Extends b T) :
    Extends (doubleBasis b (auxiliary G ha)) (paired (G.conj T) (G.conj T)) :=
  double_extends b _ ht (auxiliary_action G ha T)

def physicalChange : (X ⊕ X → ℂ) ≃ₗ[ℂ] (X ⊕ X → ℂ) :=
  (physical G ha).symm.trans (auxiliary G ha)

theorem physical_change_basis (i : (J × Bool) × Fin d) :
    physicalChange G ha (doubleBasis b (physical G ha) i) =
      doubleBasis b (auxiliary G ha) i :=
  double_change b (physical G ha) (auxiliary G ha) i

theorem physical_change_slots (u v : X → ℂ) :
    physicalChange G ha (physical G ha (u,v)) = auxiliary G ha (u,v) := by
  rw [physicalChange,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem physical_conjugate (U : Op X) :
    (physicalChange G ha).conj (paired U (G.conj U)) = paired (G.conj U) (G.conj U) := by
  apply LinearMap.ext
  intro z
  obtain ⟨⟨u,v⟩,rfl⟩ := (auxiliary G ha).surjective z
  rw [LinearEquiv.conj_apply_apply,auxiliary_action,← physical_change_slots G ha u v,
    LinearEquiv.symm_apply_apply,physical_action,physical_change_slots]

variable [Fintype J]

theorem physical_delta (ht : Extends b T) (U : Op X) :
    (fromBasis b (doubleBasis b (physical G ha)) T (paired T (G.conj T))
      ht (physical_extends b G ha ht)).delta (fun _ => U) = paired U (G.conj U) := by
  apply LinearMap.ext
  intro z
  obtain ⟨⟨u,v⟩,rfl⟩ := (physical G ha).surjective z
  rw [double_delta_at,physical_action]

theorem auxiliary_delta (ht : Extends b T) (U : Op X) :
    (fromBasis b (doubleBasis b (auxiliary G ha)) T (paired (G.conj T) (G.conj T))
      ht (auxiliary_extends b G ha ht)).delta (fun _ => U) =
        paired (G.conj U) (G.conj U) := by
  apply LinearMap.ext
  intro z
  obtain ⟨⟨u,v⟩,rfl⟩ := (auxiliary G ha).surjective z
  rw [double_delta_at,auxiliary_action]

#print axioms physical_action
#print axioms auxiliary_action
#print axioms physical_extends
#print axioms auxiliary_extends
#print axioms physical_change_basis
#print axioms physical_change_slots
#print axioms physical_conjugate
#print axioms physical_delta
#print axioms auxiliary_delta
end OrbitInsert
