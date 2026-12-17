import OrbitTriBuild
import OrbitRefPowerShift

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Build
open Module Layout
variable {J X : Type} [Fintype J] {d c : ℕ} {g u : ℝ}
    (b : Basis (J × Fin d) ℂ (X → ℂ)) (B : J → ℂ) (ρ : ℂ)
    (hg : 0 < g) (hr : 1 < ‖ρ‖) (hd : 0 < d) (hc : d+2 < c) (hu : 0 < u)

theorem tri_old (a : J) (i : Fin d) :
    triBasis b hd hc (a,⟨0,hd⟩,⟨i.val,by omega⟩) = includeOld X _ (b (a,i)) := by
  rw [include_basis]
  change (padBasis b (Extra J d c)).reindex (labels hd hc) (labels hd hc (.inl (a,i))) = _
  rw [Basis.reindex_apply,Equiv.symm_apply_apply]

theorem tri_old_action (T : Op X) (ht : Extends b T) (x : X → ℂ) :
    triRef b ρ hg hr hd hc hu (includeOld X _ x) = includeOld X _ (T x) := by
  let l := make (g:ℂ) ρ b (triangle d 0) (Complex.ofReal_ne_zero.mpr hg.ne') hr hd hc hu
  suffices l.D.comp (includeOld X _) = (includeOld X _).comp T from
    LinearMap.congr_fun this x
  apply b.ext
  rintro ⟨a,i⟩
  have hold (k : Fin d) : l.atom a 0 k.val = includeOld X _ (b (a,k)) := by
    rw [atom,dif_pos hd,dif_pos (by omega)]
    exact tri_old b hd hc a k
  have hw : l.width 0 = d := rfl
  rw [LinearMap.comp_apply,LinearMap.comp_apply,ht,← hold i,
    l.ref_at a hd (by omega),hw,if_pos i.isLt]
  split
  · rename_i hi
    exact hold ⟨_,hi⟩
  · rw [map_zero]

variable [DecidableEq J] [DecidableEq X]

theorem tri_fresh (p : Extra J d c) : triBasis b hd hc p.val = unitCol (.inr p) := by
  change (padBasis b (Extra J d c)).reindex (labels hd hc) (labels hd hc (.inr p)) = _
  rw [Basis.reindex_apply,Equiv.symm_apply_apply,padBasis,Basis.map_apply]
  funext x
  cases x with
  | inl x =>
    change (b.prod (Pi.basisFun ℂ _) (.inr p)).1 x = _
    rw [Basis.prod_apply_inr_fst]
    simp [unitCol]
  | inr y =>
    change (b.prod (Pi.basisFun ℂ _) (.inr p)).2 y = _
    rw [Basis.prod_apply_inr_snd]
    simp [Pi.basisFun_apply,Pi.single_apply,unitCol]

theorem tri_split [Fintype X] (T : Op X) (ht : Extends b T) :
    triRef b ρ hg hr hd hc hu = paired T (refTail J d d c (fun j => d-j) ρ) := by
  let l := make (g:ℂ) ρ b (triangle d 0) (Complex.ofReal_ne_zero.mpr hg.ne') hr hd hc hu
  apply split_ref l _ T (tri_old_action b ρ hg hr hd hc hu T ht)
  intro p
  rw [atom,dif_pos p.val.2.1.isLt,dif_pos p.val.2.2.isLt]
  exact tri_fresh b hd hc p

#print axioms tri_old
#print axioms tri_old_action
#print axioms tri_fresh
#print axioms tri_split
end OrbitRows.Build
