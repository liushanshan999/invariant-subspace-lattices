import OrbitGeoStar
import OrbitGeoBudget

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build Finset OrbitInsert
variable {J X : Type} [DecidableEq J] [DecidableEq X] [Fintype J] {d H m l : ℕ}
    (b b' : Basis (J × Fin d) ℂ (X → ℂ)) (len : H+l = d)
    (q : Fin m → Rule J) (s t η : ℂ)

theorem cell_step (A : Op X) (a : J) (r : Fin m) (i : Fin l) :
    paired A (copyOp J m l t) (cell X a r i) =
      if h : i.val+1 < l then t • cell X a r ⟨i.val+1,h⟩ else 0 := by
  have eq (j : Fin l) : unitCol ((a,r),j) = Pi.basisFun ℂ (Slots J m l) ((a,r),j) := by
    funext x
    simp [unitCol,Pi.basisFun_apply,Pi.single_apply]
  rw [cell,paired_right,eq,copyOp,action]
  split
  · rw [← eq]
    funext z
    cases z <;> simp [cell,unitCol]
  funext z
  cases z <;> rfl

theorem star_step {A : Op X} (ha : Extends b A) (ht : t ≠ 0)
    (a : J) (r : Fin m) (i : Fin l) :
    paired A (copyOp J m l t) (star b len q s t η a r i) =
      if h : i.val+1 < l then t • star b len q s t η a r ⟨i.val+1,h⟩ else 0 := by
  by_cases root : a = (q r).root
  · simp only [star,if_pos root,map_sub,map_add,paired_old,piece_step b len s t ha ht,
      map_smul,map_sum,cell_step]
    by_cases h : i.val+1 < l
    · simp only [dif_pos h,map_smul,smul_sub,smul_add,smul_sum,smul_comm η t]
    simp [h]
  simpa only [star,if_neg root] using cell_step t A a r i

/-- The similarity makes the raw operator block diagonal even in the
presence of all the tilted columns; no inverse-basis cost enters here. -/
theorem commute {A : Op X} (ha : Extends b A) (ht : t ≠ 0)
    (v : X ⊕ Slots J m l → ℂ) :
    tilt b len q s t η (paired A (copyOp J m l t) v) =
      paired A (copyOp J m l t) (tilt b len q s t η v) := by
  let P := paired A (copyOp J m l t)
  let U := tilt b len q s t η
  suffices U.comp P = P.comp U from LinearMap.congr_fun this v
  apply (padBasis b (Slots J m l)).ext
  rintro (p|⟨⟨a,r⟩,i⟩)
  · simp only [LinearMap.comp_apply,← include_basis,U,P,paired_old,tilt_old]
  rw [LinearMap.comp_apply,LinearMap.comp_apply,pad_cell]
  unfold U P
  rw [tilt_cell,star_step b len q s t η ha ht,cell_step]
  split <;> simp only [map_smul,map_zero,tilt_cell]

theorem change_star (a : J) (r : Fin m) (i : Fin l) :
    extend _ b b' (star b len q s t η a r i) = star b' len q s t η a r i := by
  have fixed (j : J) : extend _ b b' (cell X j r i) = cell X j r i :=
    extend_new b b' _
  simp only [star,apply_ite (extend _ b b'),map_sub,map_add,piece,map_smul,
    include_basis,extend_basis,map_sum,fixed]

#print axioms cell_step
#print axioms star_step
#print axioms commute
#print axioms change_star
end OrbitRows.Splice.Geo
