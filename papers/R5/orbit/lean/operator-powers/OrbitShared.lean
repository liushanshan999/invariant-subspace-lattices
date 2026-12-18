import OrbitTransition

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Build
open Module Finset
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X] {d : ℕ}

/-- Both systems use exactly the same gains, width and number of rows.
The two inverse-basis costs are paid before introducing any fresh dimension. -/
theorem shared (b b' : Basis (J × Fin d) ℂ (X → ℂ)) (T T' : Op X)
    (ht : Extends b T) (ht' : Extends b' T') (htb : Good T (3/2)) (htb' : Good T' (3/2))
    (A B ρ : ℂ) (hab : ‖A‖+‖B‖ ≤ 2) (hr : 1 < ‖ρ‖)
    (M : ℕ) (hm : 0 < M) {ε : ℝ} (he : 0 < ε) :
    ∃ g : ℝ, ∃ hg : 0 < g, ∃ n : ℕ, ∃ u : ℝ, ∃ hu : 0 < u,
    ∃ c : ℕ, ∃ hc : d+2 < c, M ∣ c ∧
      Accurate b T A B ρ n hg hr hc hu ε ∧ Accurate b' T' A B ρ n hg hr hc hu ε := by
  obtain ⟨L,P,hL,hP,hb⟩ := pad_uniform b
  obtain ⟨L',P',_,_,hb'⟩ := pad_uniform b'
  obtain ⟨g,hg,ge,small⟩ := choose_gain (max (∑ i, price b i) (∑ i, price b' i)) ‖B‖ he
  obtain ⟨n,u,hu,c,hc,div,ok⟩ := rectangle_uniform J d A B ρ hab hr hg M hm hg
    (hL.trans (le_max_left L L')) (hP.trans (le_max_left P P'))
  refine ⟨g,hg,n,u,hu,c,hc,div,?_,?_⟩
  · refine accurate_of_bounds b T ht htb A B ρ hab hr hg hc hu ge
      ((add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hg.le) _).trans small)
      (ok X b ?_)
    intro i
    obtain ⟨h₁,h₂⟩ := hb _ _ (labels (by omega : 0 < n+2) hc) i
    exact ⟨h₁.trans (le_max_left _ _),h₂.trans (le_max_left _ _)⟩
  · refine accurate_of_bounds b' T' ht' htb' A B ρ hab hr hg hc hu ge
      ((add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hg.le) _).trans small)
      (ok X b' ?_)
    intro i
    obtain ⟨h₁,h₂⟩ := hb' _ _ (labels (by omega : 0 < n+2) hc) i
    exact ⟨h₁.trans (le_max_right _ _),h₂.trans (le_max_right _ _)⟩

#print axioms shared
#check @shared
end OrbitRows.Build
