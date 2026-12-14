import OrbitTriSplit

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Build
open Module Layout Finset
variable {J X : Type} [Fintype J] {d c : ℕ} {g u : ℝ}
    (b : Basis (J × Fin d) ℂ (X → ℂ)) (B : J → ℂ) (ρ : ℂ)
    (hg : 0 < g) (hr : 1 < ‖ρ‖) (hd : 0 < d) (hc : d+2 < c) (hu : 0 < u)

theorem lead_old (T V : Op X) (ht : Extends b T) (r : ℂ)
    (hv : ∀ a i, r • V (b (a,i)) = B a • T (b (a,i))) (x : X → ℂ) :
    triLead b B ρ hg hr hd hc hu (includeOld X _ x) =
    r • includeOld X _ (V x) := by
  let Z := Extra J d c
  let F := triLead b B ρ hg hr hd hc hu
  suffices F.comp (includeOld X Z) = r • ((includeOld X Z).comp V) from
    LinearMap.congr_fun this x
  apply b.ext
  rintro ⟨a,i⟩
  change F (includeOld X Z (b (a,i))) = r • includeOld X Z (V (b (a,i)))
  unfold F
  rw [← map_smul,hv,map_smul,← tri_old b hd hc,triLead,leading,Basis.constr_basis]
  let l := triRow b B ρ hg hr hd hc hu a
  change l.mainCol a 0 i.val = _
  rw [mainCol,if_pos ⟨rfl,i.isLt⟩,atom,dif_pos hd,dif_pos (by omega)]
  change B a • triRef b ρ hg hr hd hc hu (triBasis b hd hc (a,⟨0,hd⟩,⟨i.val,by omega⟩)) = _
  rw [tri_old b hd hc a i,tri_old_action b ρ hg hr hd hc hu T ht]

variable [DecidableEq J] [DecidableEq X]

theorem lead_fresh (p : Extra J d c) :
    triLead b B ρ hg hr hd hc hu (unitCol (.inr p)) =
    if p.val.2.1.val + p.val.2.2.val + 1 = d then 0 else
    (triRow b B ρ hg hr hd hc hu p.val.1).atom p.val.1 (p.val.2.1.val+1) p.val.2.2.val := by
  have h : ¬ (p.val.2.1.val = 0 ∧ p.val.2.2.val < d) := p.property
  rw [← tri_fresh b hd hc p,triLead,leading,Basis.constr_basis,mainCol,if_neg h]

abbrev Up (J : Type) (d c : ℕ) := {p : Extra J d c // p.val.2.1.val+1 < d}

def rise (J : Type) (d c : ℕ) : Up J d c ↪ Extra J d c where
  toFun p := ⟨(p.val.val.1,⟨p.val.val.2.1.val+1,p.property⟩,p.val.val.2.2),
    fun e => Nat.succ_ne_zero _ e.1⟩
  inj' := by
    intro p q h
    have e := congrArg Subtype.val h
    have e1 := congrArg Prod.fst e
    have e2 := congrArg (fun z => z.2.1.val) e
    have e3 := congrArg (fun z => z.2.2) e
    exact Subtype.ext (Subtype.ext (Prod.ext e1 (Prod.ext (Fin.ext (Nat.succ.inj e2)) e3)))

theorem lead_bound [Fintype X] (T V : Op X) (ht : Extends b T) (r : ℂ)
    (hv : ∀ a i, r • V (b (a,i)) = B a • T (b (a,i))) :
    Good (triLead b B ρ hg hr hd hc hu - r • paired V 0) 1 := by
  let Z := Extra J d c
  let F := triLead b B ρ hg hr hd hc hu
  let H := F - r • paired V (0 : Op Z)
  let f : Up J d c ↪ X ⊕ Z := ⟨fun p => .inr p.val,
    Sum.inr_injective.comp Subtype.val_injective⟩
  let t : Up J d c ↪ X ⊕ Z := ⟨fun p => .inr (rise J d c p),
    Sum.inr_injective.comp (rise J d c).injective⟩
  let o : X ↪ X ⊕ Z := ⟨Sum.inl,Sum.inl_injective⟩
  have oldzero (x : X) : columns H (o x) = 0 := by
    change (F - r • paired V (0 : Op Z)) (unitCol (.inl x)) = _
    rw [LinearMap.sub_apply,LinearMap.smul_apply,paired_left,← include_unit,
      lead_old b B ρ hg hr hd hc hu T V ht r hv,sub_self]
  have z : Bound (columns H ∘ o) 0 := by
    simp [Bound,oldzero]
  have freshcol (p : Z) : columns H (.inr p) = F (unitCol (.inr p)) := by
    change (F - r • paired V (0 : Op Z)) (unitCol (.inr p)) = _
    have eq : paired V (0 : Op Z) (unitCol (.inr p)) = 0 := by
      rw [paired_right]
      funext x
      cases x <;> rfl
    rw [LinearMap.sub_apply,LinearMap.smul_apply,eq,smul_zero,sub_zero]
  let w : Up J d c → ℂ := fun p =>
    if p.val.val.2.1.val + p.val.val.2.2.val + 1 = d then 0 else 1
  have move : Bound (columns H ∘ f) 1 := by
    have h := Bound.atoms t w zero_le_one (by intro p; unfold w; split <;> simp)
    convert h using 1
    funext p x
    change columns H (.inr p.val) x = _
    rw [freshcol,lead_fresh b B ρ hg hr hd hc hu]
    have eq : (triRow b B ρ hg hr hd hc hu p.val.val.1).atom p.val.val.1
        (p.val.val.2.1.val+1) p.val.val.2.2.val = unitCol (t p) := by
      rw [atom,dif_pos p.property,dif_pos p.val.val.2.2.isLt]
      exact tri_fresh b hd hc (rise J d c p)
    rw [eq]
    unfold w
    split <;> simp [unitCol]
  refine Bound.mono (Bound.cover zero_le_one le_rfl f o move z ?_) (by simp)
  rintro (x|p)
  · exact Or.inr (Or.inl ⟨x,rfl⟩)
  by_cases h : p.val.2.1.val+1 < d
  · exact Or.inl ⟨⟨p,h⟩,rfl⟩
  right; right
  rw [freshcol,lead_fresh b B ρ hg hr hd hc hu,atom,dif_neg h,ite_self]

#print axioms lead_old
#print axioms lead_fresh
#print axioms lead_bound
end OrbitRows.Build
