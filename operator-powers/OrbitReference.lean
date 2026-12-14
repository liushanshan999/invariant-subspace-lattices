import OrbitGlobal

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Build
open Module Layout Finset
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X]
  {c d : ℕ} {g u : ℝ}

def Extends (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X) : Prop :=
  ∀ (a : J) (i : Fin d), T (b (a,i)) =
    if h : i.val+1 < d then b (a,⟨i.val+1,h⟩) else 0

variable (b : Basis (J × Fin d) ℂ (X → ℂ)) (A B ρ : ℂ)
  (hg : 0 < g) (hr : 1 < ‖ρ‖) (hc : d+2 < c) (hu : 0 < u)

omit [Fintype X] [DecidableEq J] [DecidableEq X] in
theorem old_atom (n : ℕ) (a : J) (i : Fin d) :
    (geometric b A B ρ n hg hr hc hu).atom a 0 i.val =
      includeOld X _ (b (a,i)) := by
  rw [include_basis]
  have hi := i.isLt
  rw [atom,dif_pos (by omega),dif_pos (by omega)]
  change (padBasis b (Fresh J d (n+2) c)).reindex (labels (by omega : 0 < n+2) hc)
    (labels (by omega : 0 < n+2) hc (.inl (a,i))) = _
  rw [Basis.reindex_apply,Equiv.symm_apply_apply]

omit [Fintype X] [DecidableEq J] [DecidableEq X] in
theorem old_action (n : ℕ) (T : Op X) (ht : Extends b T) (v : X → ℂ) :
    (geometric b A B ρ n hg hr hc hu).D (includeOld X _ v) = includeOld X _ (T v) := by
  let Z := Fresh J d (n+2) c
  let l := geometric b A B ρ n hg hr hc hu
  suffices l.D.comp (includeOld X Z) = (includeOld X Z).comp T from
    LinearMap.congr_fun this v
  apply b.ext
  rintro ⟨a,i⟩
  have hi := i.isLt
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ht, ← old_atom b A B ρ hg hr hc hu n a i]
  have hw : l.width 0 = d := rfl
  rw [l.ref_at a (by omega) (by omega),hw,if_pos hi]
  split
  · rename_i h
    exact old_atom b A B ρ hg hr hc hu n a ⟨_,h⟩
  · rw [map_zero]

theorem old_bound (n : ℕ) (T : Op X) (ht : Extends b T) (h : Good T (3/2)) :
    Bound (fun x : X => (geometric b A B ρ n hg hr hc hu).D
      (unitCol (.inl x))) (3/2) := by
  simp_rw [← include_unit, old_action b A B ρ hg hr hc hu n T ht]
  constructor
  · intro x
    rw [Fintype.sum_sum_type]
    simpa [includeOld] using h.1 x
  rintro (x|z)
  · exact h.2 x
  norm_num [includeOld]

#print axioms old_atom
#print axioms old_action
#print axioms old_bound
end OrbitRows.Build
