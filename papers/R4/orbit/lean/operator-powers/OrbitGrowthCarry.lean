import OrbitGrowthFinish

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Growth
open Module Build OrbitInsert Finset
variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {r s : ℝ} {d e : ℕ}

theorem pad_good {T : Op X} (h : Good T r) (hr : 0 ≤ r) :
    Good (paired T (0 : Op Z)) r := by
  have zero : Good (0 : Op Z) 0 := by simp [Good,Bound,columns]
  simpa only [max_eq_left hr] using paired_good h zero

theorem stable_good {A B : Op X} (h : Stable A B d s) (hd : 1 < d) (hb : Good B r) :
    Good A (r+s) := by
  have a := h.1 1 hd
  rw [pow_one,pow_one] at a
  simpa only [sub_add_cancel,add_comm s r] using a.plus hb

theorem carry_low {T D : Op X} {Y : Op (X ⊕ Z)} {L : Op Z}
    (h : Stable T D d s) (post : Stable Y (paired T L) e s) (hd : d ≤ e)
    (hs : 0 ≤ s) (le : s+s ≤ r) : Stable Y (paired D L) d r := by
  constructor
  · intro k hk
    have a := post.1 k (hk.trans_le hd)
    rw [paired_power] at a
    rw [paired_power]
    have b := a.plus (pad_bound_left (h.1 k hk) hs (L^k))
    rw [sub_add_sub_cancel] at b
    exact Bound.mono b le
  intro I hi a
  have v := post.2 I (hi.trans (range_mono hd)) a
  rw [paired_poly] at v
  rw [paired_poly]
  have nn : 0 ≤ ∑ j ∈ I, ‖a j‖ := sum_nonneg fun _ _ => norm_nonneg _
  have b := v.plus (pad_bound_left (h.2 I hi a) (mul_nonneg hs nn) (∑ j ∈ I, a j • L^j))
  rw [sub_add_sub_cancel,← add_mul] at b
  exact Bound.mono b (mul_le_mul_of_nonneg_right le nn)

omit [DecidableEq X] [DecidableEq Z] in
theorem lift_rows {I : Type} [Fintype I] {F : I → X → ℂ} (h : Bound F r) (hr : 0 ≤ r) :
    Bound (fun i => includeOld X Z (F i)) r := by
  constructor
  · intro i
    simpa [includeOld,Fintype.sum_sum_type] using h.1 i
  rintro (x|z)
  · exact h.2 x
  simpa [includeOld] using hr

theorem carry_affine {T D : Op X} {Y : Op (X ⊕ Z)} {A B : ℂ}
    (h : Stable T D d s) (hd : 1 < d) (hs : 0 ≤ s) (le : s+2*s ≤ r)
    (hab : ‖A‖+‖B‖ ≤ 2)
    (aff : Bound (fun x : X => (Y^e) (unitCol (.inl x)) -
      includeOld X Z (A • unitCol x + B • T (unitCol x))) s) :
    Bound (fun x : X => (Y^e) (unitCol (.inl x)) -
      includeOld X Z (A • unitCol x + B • D (unitCol x))) r := by
  have a := h.1 1 hd
  rw [pow_one,pow_one] at a
  have b := lift_rows (Z := Z) (Bound.scale a B) (mul_nonneg (norm_nonneg _) hs)
  have f := aff.add b
  have eq : (fun x : X => (Y^e) (unitCol (.inl x)) -
      includeOld X Z (A • unitCol x + B • T (unitCol x))) +
      (fun x => includeOld X Z ((B • columns (T-D)) x)) =
      (fun x : X => (Y^e) (unitCol (.inl x)) -
      includeOld X Z (A • unitCol x + B • D (unitCol x))) := by
    funext x
    have col : columns (T-D) x = T (unitCol x) - D (unitCol x) := rfl
    simp only [Pi.add_apply,Pi.smul_apply,col,smul_sub,map_sub,map_add]
    abel
  rw [eq] at f
  exact f.mono ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (show ‖B‖ ≤ 2 by linarith [norm_nonneg A]) hs)).trans le)

theorem narrow {I : Type} [Fintype I] [DecidableEq I]
    (f : I ↪ X) (P : (I → ℂ) →ₗ[ℂ] (X → ℂ)) (hp : ∀ i, P (unitCol i) = unitCol (f i))
    {T : Op I} {D : Op X} (hd : ∀ x, D (P x) = P (T x)) {Y : Op (X ⊕ Z)} {A B : ℂ}
    (aff : Bound (fun x : X => (Y^e) (unitCol (.inl x)) -
      includeOld X Z (A • unitCol x + B • D (unitCol x))) r) :
    Bound (fun i : I => (Y^e) (includeOld X Z (P (unitCol i))) -
      includeOld X Z (P (A • unitCol i + B • T (unitCol i)))) r := by
  simpa only [Function.comp_def,map_add,map_smul,← hd,hp,include_unit] using aff.restrict f

#print axioms pad_good
#print axioms stable_good
#print axioms carry_low
#print axioms lift_rows
#print axioms carry_affine
#print axioms narrow
end OrbitRows.Splice.Geo.Growth
