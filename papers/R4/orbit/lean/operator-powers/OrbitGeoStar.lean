import OrbitGeoTail

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Submodule Build Finset

abbrev Slots (J : Type) (m l : ℕ) := (J × Fin m) × Fin l

variable {J X : Type} [DecidableEq J] [DecidableEq X] {d H m l : ℕ}
    (b : Basis (J × Fin d) ℂ (X → ℂ)) (len : H+l = d)
    (q : Fin m → Rule J) (s t η : ℂ)

def cell (X : Type) [DecidableEq X] (a : J) (r : Fin m) (i : Fin l) :
    X ⊕ Slots J m l → ℂ := unitCol (.inr ((a,r),i))

/-- One primary column and one independent cancellation column per
other participant. Unused slots stay standard. -/
def star (a : J) (r : Fin m) (i : Fin l) : X ⊕ Slots J m l → ℂ :=
  if a = (q r).root then
    includeOld X _ (piece b len s t (q r).src i) +
      η • cell X a r i - ∑ j ∈ (q r).others, cell X j r i
  else cell X a r i

theorem offset (r : Fin m) (i : Fin l) :
    star b len q s t η (q r).root r i +
      ∑ a ∈ (q r).others, star b len q s t η a r i =
    includeOld X _ (piece b len s t (q r).src i) + η • cell X (q r).root r i := by
  have h : ∀ a ∈ (q r).others, star b len q s t η a r i = cell X a r i := by
    intro a ha
    rw [star,if_neg (show a ≠ (q r).root from fun e => (q r).separate (e ▸ ha))]
  rw [sum_congr rfl h,star,if_pos rfl,sub_add_cancel]

variable [Fintype J]

def tilt : Op (X ⊕ Slots J m l) :=
  (padBasis b _).constr ℂ (Sum.elim (fun p => includeOld X _ (b p))
    (fun p => star b len q s t η p.1.1 p.1.2 p.2))

theorem tilt_old (v : X → ℂ) :
    tilt b len q s t η (includeOld X _ v) = includeOld X _ v := by
  suffices (tilt b len q s t η).comp (includeOld X _) = includeOld X _ from
    LinearMap.congr_fun this v
  apply b.ext
  intro p
  rw [LinearMap.comp_apply,include_basis,tilt,Basis.constr_basis]
  exact include_basis b p

theorem pad_cell (a : J) (r : Fin m) (i : Fin l) :
    padBasis b (Slots J m l) (.inr ((a,r),i)) = cell X a r i := by
  rw [padBasis,Basis.map_apply]
  funext x
  cases x with
  | inl x =>
    change (b.prod (Pi.basisFun ℂ _) (.inr ((a,r),i))).1 x = _
    rw [Basis.prod_apply_inr_fst]
    simp [cell,unitCol]
  | inr y =>
    change (b.prod (Pi.basisFun ℂ _) (.inr ((a,r),i))).2 y = _
    rw [Basis.prod_apply_inr_snd]
    simp [Pi.basisFun_apply,Pi.single_apply,cell,unitCol]

theorem tilt_cell (a : J) (r : Fin m) (i : Fin l) :
    tilt b len q s t η (cell X a r i) = star b len q s t η a r i := by
  rw [← pad_cell b,tilt,Basis.constr_basis]
  rfl

theorem tilt_onto (he : η ≠ 0) : Function.Surjective (tilt b len q s t η) := by
  let R := LinearMap.range (tilt b len q s t η)
  have old (x : X → ℂ) : includeOld X (Slots J m l) x ∈ R :=
    ⟨_,tilt_old b len q s t η x⟩
  have col (a : J) (r : Fin m) (i : Fin l) : star b len q s t η a r i ∈ R :=
    ⟨_,tilt_cell b len q s t η a r i⟩
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← (padBasis b (Slots J m l)).span_eq]
  apply span_le.mpr
  rintro _ ⟨p|⟨⟨a,r⟩,i⟩,rfl⟩
  · rw [← include_basis]
    exact old _
  rw [pad_cell]
  by_cases h : a = (q r).root
  · subst a
    have sum : (∑ j ∈ (q r).others, star b len q s t η j r i) ∈ R :=
      R.sum_mem fun j _ => col j r i
    have hx := R.add_mem (col (q r).root r i) sum
    rw [offset] at hx
    have hy := R.sub_mem hx (old (piece b len s t (q r).src i))
    rw [add_sub_cancel_left] at hy
    simpa only [inv_smul_smul₀ he] using R.smul_mem η⁻¹ hy
  simpa only [star,if_neg h] using col a r i

def bend [Fintype X] (he : η ≠ 0) :
    (X ⊕ Slots J m l → ℂ) ≃ₗ[ℂ] (X ⊕ Slots J m l → ℂ) :=
  LinearEquiv.ofBijective (tilt b len q s t η)
    ⟨LinearMap.injective_iff_surjective.mpr (tilt_onto b len q s t η he),
      tilt_onto b len q s t η he⟩

#print axioms offset
#print axioms tilt_old
#print axioms pad_cell
#print axioms tilt_cell
#print axioms tilt_onto
end OrbitRows.Splice.Geo
