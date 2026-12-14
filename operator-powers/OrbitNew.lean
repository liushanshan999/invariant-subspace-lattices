import OrbitCover

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Build
open Module Layout
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X]
  {n c d : ℕ} {g u : ℝ}

theorem new_bound (b : Basis (J × Fin d) ℂ (X → ℂ)) (A B ρ : ℂ)
    (hg : 0 < g) (hr : 1 < ‖ρ‖) (hc : d+2 < c) (hu : 0 < u)
    (last : Bound (fun i : J × Fin d => ((geometric b A B ρ n hg hr hc hu).Y ^ c)
      (unitCol (freshIndex X J hc n n (.inl i)))) 6) :
    Bound (fun p : Fresh J d (n+2) c =>
      ((geometric b A B ρ n hg hr hc hu).Y ^ c) (unitCol (.inr p))) 10 := by
  let l := geometric b A B ρ n hg hr hc hu
  let f : Moving J d n c ↪ Fresh J d (n+2) c := ⟨Subtype.val,Subtype.val_injective⟩
  let t : J × Fin d ↪ Fresh J d (n+2) c :=
    ⟨fun i => position hc n n (.inl i), by
      intro i j h
      exact Sum.inl.inj ((freshIndex X J hc n n).injective
        (show freshIndex X J hc n n (.inl i) = freshIndex X J hc n n (.inl j) from
          congrArg Sum.inr h))⟩
  rw [show (10:ℝ) = 4+6 by norm_num]
  refine Bound.cover (by norm_num) (by norm_num) f t
    (moving_bound b A B ρ hg hr hc hu) last ?_
  intro p
  by_cases h : p.val.2.1.val+1 < n+2
  · exact Or.inl ⟨⟨p,h⟩,rfl⟩
  right
  by_cases j : p.val.2.2.val < d
  · left
    refine ⟨(p.val.1,⟨_,j⟩), Subtype.ext (Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl))⟩
    change min n n + 1 = p.val.2.1.val
    have := p.val.2.1.isLt
    omega
  right
  rw [← standard b A B ρ hg hr hc hu p, l.gap_cross (fun _ => rfl) _ p.val.2.1.isLt
    (not_lt.mp j) p.val.2.2.isLt,if_neg h]

#print axioms new_bound
end OrbitRows.Build
