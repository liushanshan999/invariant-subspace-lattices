import OrbitGeoStar

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Submodule Build Finset OrbitInsert

variable {J X : Type} [DecidableEq J] {d H m l : ℕ}
    (b : Basis (J × Fin d) ℂ (X → ℂ)) (len : H+l = d)
    (q : Fin m → Rule J) (s t η : ℂ) (I : Finset J)

def Respects : Prop :=
  ∀ r, (q r).root ∈ I → (q r).others ⊆ I → (q r).src ∈ I

def missing (w : Rule J) (I : Finset J) : J := by
  classical
  exact if h : ∃ a ∈ w.others, a ∉ I then h.choose else w.root

variable [Fintype J]

/-- The correction uses only the independent new coordinates, even when
the basis on the old space is very ill-conditioned. -/
def repair : (Slots J m l → ℂ) →ₗ[ℂ] (X → ℂ) := by
  classical
  exact (Pi.basisFun ℂ _).constr ℂ fun p =>
    if p.1.1 ∉ I ∧ p.1.1 = missing (q p.1.2) I ∧ p.1.1 ∈ (q p.1.2).others
    then piece b len s t (q p.1.2).src p.2 else 0

def freshPart (X Y : Type) : (X ⊕ Y → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun v y := v (.inr y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def corr := (repair b len q s t I).comp (freshPart X _)

theorem corr_old (v : X → ℂ) :
    corr b len q s t I (includeOld X _ v) = 0 :=
  map_zero (repair b len q s t I)

theorem repair_scale : repair b len q s t I = s • repair b len q 1 t I := by
  classical
  apply (Pi.basisFun ℂ _).ext
  intro p
  simp only [LinearMap.smul_apply,repair,Basis.constr_basis]
  split <;> simp [piece,smul_smul]

variable [DecidableEq X]

theorem corr_cell (a : J) (r : Fin m) (i : Fin l) :
    corr b len q s t I (cell X a r i) =
      if a ∉ I ∧ a = missing (q r) I ∧ a ∈ (q r).others
      then piece b len s t (q r).src i else 0 := by
  classical
  have e : freshPart X _ (cell X a r i) = Pi.basisFun ℂ _ ((a,r),i) := by
    funext x
    change unitCol (.inr ((a,r),i) : X ⊕ Slots J m l) (.inr x) = _
    simp [unitCol,Pi.basisFun_apply,Pi.single_apply]
  rw [corr,LinearMap.comp_apply,e,repair,Basis.constr_basis]

def retreat := crop X (Slots J m l) + corr b len q s t I

omit [DecidableEq X] in
theorem retreat_old (v : X → ℂ) :
    retreat b len q s t I (includeOld X _ v) = v := by
  rw [retreat,LinearMap.add_apply,corr_old,add_zero]
  rfl

theorem retreat_cell (a : J) (r : Fin m) (i : Fin l) :
    retreat b len q s t I (cell X a r i) =
      if a ∉ I ∧ a = missing (q r) I ∧ a ∈ (q r).others
      then piece b len s t (q r).src i else 0 := by
  have e : crop X _ (cell X a r i) = 0 := by
    funext x
    change unitCol (.inr ((a,r),i) : X ⊕ Slots J m l) (.inl x) = 0
    simp [unitCol]
  rw [retreat,LinearMap.add_apply,e,zero_add,corr_cell]

theorem retreat_star (L : Submodule ℂ (X → ℂ))
    (ok : ∀ r, (q r).root ∈ I → (q r).others ⊆ I → tail b (q r).src H ≤ L)
    (a : J) (ha : a ∈ I) (r : Fin m) (i : Fin l) :
    retreat b len q s t I (star b len q s t η a r i) ∈ L := by
  have zero (j : J) (hj : j ∈ I) : retreat b len q s t I (cell X j r i) = 0 := by
    rw [retreat_cell,if_neg (fun h => h.1 hj)]
  by_cases h : a = (q r).root
  · subst a
    rw [star,if_pos rfl,map_sub,map_add,map_smul,map_sum,retreat_old,zero _ ha,
      smul_zero,add_zero]
    by_cases full : (q r).others ⊆ I
    · rw [sum_eq_zero (fun j hj => zero j (full hj)),sub_zero]
      exact ok r ha full (piece_mem b len s t _ i)
    have ex : ∃ j ∈ (q r).others, j ∉ I := not_subset.mp full
    have hm : missing (q r) I ∈ (q r).others ∧ missing (q r) I ∉ I := by
      rw [missing,dif_pos ex]
      exact ex.choose_spec
    rw [sum_eq_single_of_mem (missing (q r) I) hm.1,retreat_cell,
      if_pos ⟨hm.2,rfl,hm.1⟩,sub_self]
    · exact zero_mem _
    intro j _ hj
    rw [retreat_cell,if_neg (fun u => hj u.2.1)]
  rw [star,if_neg h,zero _ ha]
  exact zero_mem _

#print axioms corr_old
#print axioms repair_scale
#print axioms corr_cell
#print axioms retreat_old
#print axioms retreat_cell
#print axioms retreat_star
end OrbitRows.Splice.Geo
