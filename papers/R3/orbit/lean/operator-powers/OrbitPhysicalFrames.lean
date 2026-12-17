import OrbitPhysicalBasis

set_option autoImplicit false
noncomputable section
namespace OrbitInsert
open OrbitRows OrbitRows.Build Module
variable {J X : Type} {d : ℕ} (b : Basis (J × Fin d) ℂ (X → ℂ))
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)

/-- The old projection is `v`; the fresh block records the difference `a G(u-v)`. -/
def physical : ((X → ℂ) × (X → ℂ)) ≃ₗ[ℂ] (X ⊕ X → ℂ) :=
  LinearEquiv.trans
    { toFun := fun z => (z.2,a • G (z.1-z.2))
      invFun := fun z => (z.1 + G.symm (a⁻¹ • z.2),z.1)
      map_add' := by rintro ⟨u,v⟩ ⟨s,t⟩; simp [add_sub_add_comm,smul_add]
      map_smul' := by rintro k ⟨u,v⟩; simp [← smul_sub,smul_comm a k]
      left_inv := by rintro ⟨u,v⟩; simp [inv_smul_smul₀ ha]
      right_inv := by rintro ⟨u,v⟩; simp [smul_inv_smul₀ ha] }
    (LinearEquiv.sumArrowLequivProdArrow X X ℂ ℂ).symm

/-- The same slots in the auxiliary chart. -/
def auxiliary : ((X → ℂ) × (X → ℂ)) ≃ₗ[ℂ] (X ⊕ X → ℂ) :=
  LinearEquiv.trans
    { toFun := fun z => (G z.2,a • G z.1)
      invFun := fun z => (G.symm (a⁻¹ • z.2),G.symm z.1)
      map_add' := by simp [smul_add]
      map_smul' := by simp [smul_comm a]
      left_inv := by rintro ⟨u,v⟩; simp [inv_smul_smul₀ ha]
      right_inv := by rintro ⟨u,v⟩; simp [smul_inv_smul₀ ha] }
    (LinearEquiv.sumArrowLequivProdArrow X X ℂ ℂ).symm

theorem physical_send (u v : X → ℂ) :
    send b (doubleBasis b (physical G ha)) false u = Sum.elim (0 : X → ℂ) (a • G u) ∧
    send b (doubleBasis b (physical G ha)) true v = Sum.elim v (a • G (-v)) := by
  obtain ⟨h,k⟩ := double_send b (physical G ha) u v
  rw [h,k]
  change Sum.elim (0 : X → ℂ) (a • G (u-0)) = _ ∧ Sum.elim v (a • G (0-v)) = _
  rw [sub_zero,zero_sub]
  exact ⟨rfl,rfl⟩

theorem auxiliary_send (u v : X → ℂ) :
    send b (doubleBasis b (auxiliary G ha)) false u = Sum.elim (0 : X → ℂ) (a • G u) ∧
    send b (doubleBasis b (auxiliary G ha)) true v = Sum.elim (G v) (0 : X → ℂ) := by
  obtain ⟨h,k⟩ := double_send b (auxiliary G ha) u v
  rw [h,k]
  change Sum.elim (G 0) (a • G u) = _ ∧ Sum.elim (G v) (a • G 0) = _
  rw [map_zero,smul_zero]
  exact ⟨rfl,rfl⟩

theorem physical_take (z : X ⊕ X → ℂ) :
    takeEnd b (doubleBasis b (physical G ha)) false z =
      crop X X z + G.symm (a⁻¹ • fun x => z (.inr x)) ∧
    takeEnd b (doubleBasis b (physical G ha)) true z = crop X X z := by
  have h := double_take b (physical G ha) ((physical G ha).symm z).1
    ((physical G ha).symm z).2
  rw [Prod.mk.eta,LinearEquiv.apply_symm_apply] at h
  exact h

theorem auxiliary_take (z : X ⊕ X → ℂ) :
    takeEnd b (doubleBasis b (auxiliary G ha)) false z =
      G.symm (a⁻¹ • fun x => z (.inr x)) ∧
    takeEnd b (doubleBasis b (auxiliary G ha)) true z = G.symm (crop X X z) := by
  have h := double_take b (auxiliary G ha) ((auxiliary G ha).symm z).1
    ((auxiliary G ha).symm z).2
  rw [Prod.mk.eta,LinearEquiv.apply_symm_apply] at h
  exact h

theorem physical_diagonal (v : X → ℂ) : physical G ha (v,v) = includeOld X X v := by
  change Sum.elim v (a • G (v-v)) = _
  rw [sub_self,map_zero,smul_zero]
  rfl

#print axioms physical_send
#print axioms auxiliary_send
#print axioms physical_take
#print axioms auxiliary_take
#print axioms physical_diagonal
end OrbitInsert
