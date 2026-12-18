import OrbitTriPair

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Build
open Module Layout
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X] {d : ℕ}

/-- Retain the actual row systems for later concatenation. -/
def Made {c : ℕ} (b b' : Basis (J × Fin d) ℂ (X → ℂ)) (w : J → ℂ)
    (ρ : ℂ) (R : ℝ) (W W' : Op (X ⊕ Extra J d c)) : Prop :=
  ∃ g u : ℝ, ∃ hg : 0 < g, ∃ hu : 0 < u, ∃ hr : 1 < ‖ρ‖, ∃ hd : 0 < d, ∃ hc : d+2 < c,
    W = triOp b (fun a => (R:ℂ)*w a) ρ hg hr hd hc hu ∧
    W' = triOp b' (fun a => (R:ℂ)*w a) ρ hg hr hd hc hu

/-- Both frames use exactly the same triangular chain, including the
row length, and the extended change of basis fixes the new coordinates. -/
theorem tri_joint (b b' : Basis (J × Fin d) ℂ (X → ℂ)) (w : J → ℂ)
    (hd : 0 < d) (T V T' V' : Op X) (ht : Extends b T) (ht' : Extends b' T')
    (hv : ∀ a i, V (b (a,i)) = w a • T (b (a,i)))
    (hv' : ∀ a i, V' (b' (a,i)) = w a • T' (b' (a,i)))
    (ρ : ℂ) (hr : 1 < ‖ρ‖) (N : ℕ) {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) (hε : ε ≤ 1) :
    ∃ c : ℕ, d+2 < c ∧ N < c ∧
    ∃ W W' : Op (X ⊕ Extra J d c),
      Made b b' w ρ R W W' ∧
      (∀ v, extend _ b b' (W v) = W' (extend _ b b' v)) ∧
      TriGood T V W ρ R ε ∧ TriGood T' V' W' ρ R ε := by
  obtain ⟨L,P,hL,hP,hb⟩ := pad_uniform b
  obtain ⟨L',P',_,_,hb'⟩ := pad_uniform b'
  let B := fun a => (R:ℂ)*w a
  obtain ⟨g,hg,u,hu,c,hc,hn,good⟩ := tri_uniform J hd B ρ hr N
    (zero_le_one.trans (hL.trans (le_max_left L L')))
    (zero_le_one.trans (hP.trans (le_max_left P P'))) he
  refine ⟨c,hc,hn,_,_,?_,tri_change b b' ρ hg hr hd hc hu B,?_,?_⟩
  · exact ⟨g,u,hg,hu,hr,hd,hc,rfl,rfl⟩
  · apply tri_good b w ρ hg hr hd hc hu T V ht hv hR hε
    apply good X b
    intro p
    obtain ⟨f,k⟩ := hb _ _ (labels hd hc) p
    exact ⟨f.trans (le_max_left _ _),k.trans (le_max_left _ _)⟩
  · apply tri_good b' w ρ hg hr hd hc hu T' V' ht' hv' hR hε
    apply good X b'
    intro p
    obtain ⟨f,k⟩ := hb' _ _ (labels hd hc) p
    exact ⟨f.trans (le_max_right _ _),k.trans (le_max_right _ _)⟩

#print axioms tri_joint
#check @tri_joint
end OrbitRows.Build
