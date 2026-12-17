import OrbitPortsBasis

set_option autoImplicit false
noncomputable section
namespace OrbitInsert
open OrbitRows OrbitRows.Build Module
variable {J X Y : Type} {d : ℕ}
    (b : Basis (J × Fin d) ℂ (X → ℂ))
    (F : ((X → ℂ) × (X → ℂ)) ≃ₗ[ℂ] (Y → ℂ))

def doubleLabels (J : Type) (d : ℕ) :
    ((J × Fin d) ⊕ (J × Fin d)) ≃ ((J × Bool) × Fin d) where
  toFun := Sum.elim (fun i => ((i.1,false),i.2)) (fun i => ((i.1,true),i.2))
  invFun i := if i.1.2 then .inr (i.1.1,i.2) else .inl (i.1.1,i.2)
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by rintro ⟨⟨j,k⟩,i⟩; cases k <;> rfl

/-- The same old chains in each slot, in the coordinates chosen by `F`. -/
def doubleBasis : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ) :=
  ((b.prod b).reindex (doubleLabels J d)).map F

theorem double_left (i : J × Fin d) :
    doubleBasis b F ((i.1,false),i.2) = F (b i,0) := by
  rw [doubleBasis,Basis.map_apply,Basis.reindex_apply]
  change F (b.prod b (.inl i)) = _
  exact congrArg F (Prod.ext (b.prod_apply_inl_fst b i) (b.prod_apply_inl_snd b i))

theorem double_right (i : J × Fin d) :
    doubleBasis b F ((i.1,true),i.2) = F (0,b i) := by
  rw [doubleBasis,Basis.map_apply,Basis.reindex_apply]
  change F (b.prod b (.inr i)) = _
  exact congrArg F (Prod.ext (b.prod_apply_inr_fst b i) (b.prod_apply_inr_snd b i))

theorem double_send (u v : X → ℂ) :
    send b (doubleBasis b F) false u = F (u,0) ∧
    send b (doubleBasis b F) true v = F (0,v) := by
  constructor
  · suffices send b (doubleBasis b F) false = F.toLinearMap.comp (.inl ℂ _ _) from
      LinearMap.congr_fun this u
    apply b.ext
    intro i
    rw [send,Basis.constr_basis]
    exact double_left b F i
  suffices send b (doubleBasis b F) true = F.toLinearMap.comp (.inr ℂ _ _) from
    LinearMap.congr_fun this v
  apply b.ext
  intro i
  rw [send,Basis.constr_basis]
  exact double_right b F i

theorem double_sum (u v : X → ℂ) :
    send b (doubleBasis b F) false u + send b (doubleBasis b F) true v = F (u,v) := by
  rw [(double_send b F u v).1,(double_send b F u v).2,← map_add]
  simp

theorem double_take (u v : X → ℂ) :
    takeEnd b (doubleBasis b F) false (F (u,v)) = u ∧
    takeEnd b (doubleBasis b F) true (F (u,v)) = v := by
  have h := recover_slots b (doubleBasis b F) (F (u,v))
  rw [double_sum] at h
  exact Prod.mk.inj (F.injective h)

theorem double_extends {T : Op X} {D : Op Y} (ht : Extends b T)
    (h : ∀ u v, D (F (u,v)) = F (T u,T v)) : Extends (doubleBasis b F) D := by
  rintro ⟨j,k⟩ i
  cases k
  · rw [double_left b F (j,i),h,ht,map_zero]
    split
    · exact (double_left b F (j,_)).symm
    · exact F.map_zero
  rw [double_right b F (j,i),h,ht,map_zero]
  split
  · exact (double_right b F (j,_)).symm
  · exact F.map_zero

theorem double_change (F' : ((X → ℂ) × (X → ℂ)) ≃ₗ[ℂ] (Y → ℂ))
    (i : (J × Bool) × Fin d) :
    (F.symm.trans F') (doubleBasis b F i) = doubleBasis b F' i := by
  rw [doubleBasis,doubleBasis,Basis.map_apply,Basis.map_apply,
    LinearEquiv.trans_apply,F.symm_apply_apply]

variable [Fintype J] {T : Op X} {D : Op Y}

theorem double_delta_at (ht : Extends b T) (hf : Extends (doubleBasis b F) D)
    (U : Bool → Op X) (u v : X → ℂ) :
    (fromBasis b (doubleBasis b F) T D ht hf).delta U (F (u,v)) =
      F (U false u,U true v) := by
  simp only [Ports.delta,fromBasis,LinearMap.add_apply,LinearMap.comp_apply,
    (double_take b F u v).1,(double_take b F u v).2,double_sum]

#print axioms double_left
#print axioms double_right
#print axioms double_send
#print axioms double_sum
#print axioms double_take
#print axioms double_extends
#print axioms double_change
#print axioms double_delta_at
end OrbitInsert
