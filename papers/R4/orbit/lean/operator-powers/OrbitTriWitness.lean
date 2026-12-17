import OrbitTriChain
import OrbitCoefficients

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Build
open Module Layout
variable {J X : Type} [Fintype J] {d c : ℕ} {g u : ℝ}
    (f : Basis (J × Fin d) ℂ (X → ℂ)) (B : J → ℂ) (ρ : ℂ)
    (hg : 0 < g) (hr : 1 < ‖ρ‖) (hd : 0 < d) (hc : d+2 < c) (hu : 0 < u)

theorem rows_power (a : J) (i : Fin (d*c)) :
    rows f B ρ hg hr hd hc hu (a,i) =
      (triOp f B ρ hg hr hd hc hu ^ i.val) (includeOld X _ (f (a,⟨0,hd⟩))) := by
  rw [rows,flat_at,stream,include_basis]
  exact congrArg ((triOp f B ρ hg hr hd hc hu ^ i.val) ·)
    (retains f (triangle d (B a)) (g:ℂ) ρ (Complex.ofReal_ne_zero.mpr hg.ne')
      hr hd hc hu a ⟨0,hd⟩)

theorem Made.chains {b b' : Basis (J × Fin d) ℂ (X → ℂ)}
    {w : J → ℂ} {r : ℂ} {R : ℝ} {W W' : Op (X ⊕ Extra J d c)}
    (h : Made b b' w r R W W') :
    ∃ s s' : Basis (J × Fin (d*c)) ℂ (X ⊕ Extra J d c → ℂ),
      Extends s W ∧ Extends s' W' ∧ (∀ p, extend _ b b' (s p) = s' p) ∧
      ∀ (a : J) (i : Fin d), ∃ k : Fin (d*c), k.val = i.val ∧
        s (a,k) = includeOld X _ (b (a,i)) ∧ s' (a,k) = includeOld X _ (b' (a,i)) := by
  obtain ⟨g,u,hg,hu,hr,hd,hc,rfl,rfl⟩ := h
  let C := fun a => (R:ℂ)*w a
  refine ⟨rows b C r hg hr hd hc hu,rows b' C r hg hr hd hc hu,
    flat_shift _ _ _ hd,flat_shift _ _ _ hd,?_,?_⟩
  · rintro ⟨a,i⟩
    rw [rows_power,rows_power]
    have eq := OrbitInsert.propagate (extend (Extra J d c) b b').toLinearMap
      _ _ (tri_change b b' r hg hr hd hc hu C) i.val
      (includeOld X _ (b (a,⟨0,hd⟩)))
    simp only [LinearEquiv.coe_coe,include_basis,extend_basis] at eq
    rw [include_basis,include_basis]
    exact eq
  · intro a i
    refine ⟨finProdFinEquiv (⟨0,hd⟩,⟨i.val,by omega⟩),?_,
      rows_old b C r hg hr hd hc hu a i,rows_old b' C r hg hr hd hc hu a i⟩
    change i.val + c * 0 = i.val
    simp

#print axioms rows_power
#print axioms Made.chains
end OrbitRows.Build
