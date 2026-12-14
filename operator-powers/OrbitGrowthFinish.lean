import OrbitGrowthTransition

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Growth
open Module Build OrbitInsert Finset
variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X] {d c : ℕ}

def Finishes (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X) (A B ρ : ℂ)
    (n : ℕ) {g u : ℝ} (hg : 0 < g) (hr : 1 < ‖ρ‖) (hc : d+2 < c) (hu : 0 < u)
    (ε : ℝ) : Prop :=
  let W := geometric b A B ρ n hg hr hc hu
  let L := refTail J d (n+2) c (fun _ => d) ρ
  Extends (strip W) W.Y ∧ Accurate b T A B ρ n hg hr hc hu ε ∧
  Stable W.Y (paired T L) d ε ∧
  (∀ I : Finset J, (colours b I 0).map (includeOld X _) ≤ colours (strip W) I 0 ∧
    (colours (strip W) I 0).map (crop X _) = colours b I 0) ∧
  ∀ s : Finset ℕ, s ⊆ range d → ∀ (a : ℕ → ℂ) (V : Op X) (M δ : ℝ), 0 ≤ M → 0 < δ →
    (∑ j ∈ s, ‖a j‖) ≤ M*(δ/16/2) → Good ((∑ j ∈ s, a j • T^j) - V) (M*δ/4) →
    Good ((∑ j ∈ s, a j • W.Y^j) - paired V 0) (M*δ - ∑ j ∈ s, ‖a j‖)

/-- A common affine rectangle for the two charts.  The new weight and all
dimensions are fixed before specifying the sparse polynomial or its target. -/
theorem finish (b b' : Basis (J × Fin d) ℂ (X → ℂ)) (T T' S : Op X)
    (hs : ∀ i, S (b i) = b' i) (ht : Extends b T) (ht' : Extends b' T')
    (hold : Good T (3/2)) (hold' : Good T' (3/2))
    (A B : ℂ) (hab : ‖A‖ + ‖B‖ ≤ 2) (M : ℕ) (hm : 0 < M)
    {η ε : ℝ} (hη : 0 < η) (he : 0 < ε) (le : ε ≤ 1) :
    ∃ ρ : ℂ, ∃ hr : 1 < ‖ρ‖, ‖ρ‖ ≤ 1+η ∧ ‖ρ‖^d ≤ 2 ∧
    ∃ g : ℝ, ∃ hg : 0 < g, ∃ n : ℕ, ∃ u : ℝ, ∃ hu : 0 < u,
    ∃ c : ℕ, ∃ hc : d+2 < c, M ∣ c ∧
    let W := geometric b A B ρ n hg hr hc hu
    let W' := geometric b' A B ρ n hg hr hc hu
    let L := refTail J d (n+2) c (fun _ => d) ρ
    let G := paired S (LinearMap.id : Op (Fresh J d (n+2) c))
    Good L ‖ρ‖ ∧ (∀ i, G (strip W i) = strip W' i) ∧ (∀ v, G (W.Y v) = W'.Y (G v)) ∧
    Finishes b T A B ρ n hg hr hc hu ε ∧ Finishes b' T' A B ρ n hg hr hc hu ε := by
  obtain ⟨ρ,hr,tiny,pow⟩ := slow_weight d hη
  have seq : ∀ i, b.equiv b' (Equiv.refl _) (b i) = b' i := by
    intro i
    rw [Basis.equiv_apply]
    rfl
  obtain ⟨g,hg,n,u,hu,c,hc,div,_,_,comm,hl,_,_,ok,ok',st,st'⟩ :=
    poly_transition b b' T T' _ seq ht ht' hold hold' A B ρ hab hr M hm he
  refine ⟨ρ,hr,tiny,pow,g,hg,n,u,hu,c,hc,div,?_⟩
  intro W W' L G
  have chart : G = (extend _ b b').toLinearMap := (extend_chart b b' S hs).symm
  have run (p : Basis (J × Fin d) ℂ (X → ℂ)) (D : Op X)
      (acc : Accurate p D A B ρ n hg hr hc hu ε)
      (stable : Stable (geometric p A B ρ n hg hr hc hu).Y (paired D L) d ε) :
      Finishes p D A B ρ n hg hr hc hu ε := by
    refine ⟨strip_shift _ (by omega),acc,stable,strip_colours p A B ρ n hg hr hc hu,?_⟩
    intro s sub a V R δ hR hδ cost err
    exact real_budget stable le hl hr.le pow s sub a
      (by linarith only [cost,mul_nonneg hR hδ.le]) err
  rw [chart]
  exact ⟨hl,strip_change b b' A B ρ n hg hr hc hu,comm,run b T ok st,run b' T' ok' st'⟩

#print axioms finish
end OrbitRows.Splice.Geo.Growth
