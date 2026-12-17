import OrbitRefPowerShift
import OrbitSplice
import OrbitJoint

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Build
open Module Finset Splice
variable {J X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {d : ℕ}

/-- The real transition can be tested on any sparse interpolant.
The cost on the head and the cost on the new tail are not added. -/
theorem real_poly {T : Op X} {L : Op Z} {Y : Op (X ⊕ Z)} {ε r : ℝ}
    (small : Stable Y (paired T L) d ε) (hl : Good L r)
    (s : Finset ℕ) (hs : s ⊆ range d) (a : ℕ → ℂ) (h : ∀ j ∈ s, r^j ≤ 2)
    {V : Op X} {M : ℝ} (hv : Good ((∑ j ∈ s, a j • T^j) - V) M) :
    Good ((∑ j ∈ s, a j • Y^j) - paired V (0 : Op Z))
      (ε * ∑ j ∈ s, ‖a j‖ + max M (2 * ∑ j ∈ s, ‖a j‖)) := by
  have hp := (small.2 s hs a).plus (paired_estimate hl s a h hv)
  rwa [sub_add_sub_cancel] at hp

/-- A coefficient budget and a head-error budget paid before the
rectangle imply the final combined budget for the same coefficients. -/
theorem real_budget {T : Op X} {L : Op Z} {Y : Op (X ⊕ Z)} {ε r δ : ℝ}
    (small : Stable Y (paired T L) d ε) (he : ε ≤ 1) (hl : Good L r) (hr : 1 ≤ r)
    (hd : r^d ≤ 2) (s : Finset ℕ) (hs : s ⊆ range d) (a : ℕ → ℂ)
    (ha : (∑ j ∈ s, ‖a j‖) ≤ δ/4) {V : Op X} (hv : Good ((∑ j ∈ s, a j • T^j) - V) (δ/4)) :
    Good ((∑ j ∈ s, a j • Y^j) - paired V (0 : Op Z)) (δ - ∑ j ∈ s, ‖a j‖) := by
  have h (j : ℕ) (hj : j ∈ s) := (pow_le_pow_right₀ hr (mem_range.mp (hs hj)).le).trans hd
  have nn : 0 ≤ ∑ j ∈ s, ‖a j‖ := sum_nonneg fun _ _ => norm_nonneg _
  have mul := mul_le_mul_of_nonneg_right he nn
  refine Bound.mono (real_poly small hl s hs a h hv) ?_
  rw [add_max]
  exact max_le (by linarith) (by linarith)

variable [Fintype J] [DecidableEq J]
variable (b b' : Basis (J × Fin d) ℂ (X → ℂ))

/-- The common choice of parameters gives both the high-power visit
and simultaneous low-degree estimates on the same two actual operators.
The tolerance is chosen before the dimensions of the extension. -/
theorem poly_transition (T T' : Op X) (S : (X → ℂ) ≃ₗ[ℂ] (X → ℂ))
    (hs : ∀ i, S (b i) = b' i) (ht : Extends b T) (ht' : Extends b' T')
    (hold : Good T (3/2)) (hold' : Good T' (3/2))
    (A B ρ : ℂ) (hab : ‖A‖+‖B‖ ≤ 2) (hr : 1 < ‖ρ‖)
    (M : ℕ) (hm : 0 < M) {ε : ℝ} (he : 0 < ε) :
    ∃ g : ℝ, ∃ hg : 0 < g, ∃ n : ℕ, ∃ u : ℝ, ∃ hu : 0 < u,
    ∃ c : ℕ, ∃ hc : d+2 < c, M ∣ c ∧
    let W := geometric b A B ρ n hg hr hc hu
    let W' := geometric b' A B ρ n hg hr hc hu
    let F := Fresh J d (n+2) c
    let G := extend F b b'
    let L := refTail J d (n+2) c (fun _ => d) ρ
    (∀ v, G (includeOld X F v) = includeOld X F (S v)) ∧
    (∀ z : F, G (unitCol (.inr z)) = unitCol (.inr z)) ∧
    (∀ v, G (W.Y v) = W'.Y (G v)) ∧
    Good L ‖ρ‖ ∧ W.D = paired T L ∧ W'.D = paired T' L ∧
    Accurate b T A B ρ n hg hr hc hu ε ∧ Accurate b' T' A B ρ n hg hr hc hu ε ∧
    Stable W.Y (paired T L) d ε ∧ Stable W'.Y (paired T' L) d ε := by
  let K := max (3/2) ‖ρ‖
  obtain ⟨η,hη,lt,est⟩ := low_polynomials d (show 0 ≤ K from
    le_max_of_le_right (norm_nonneg _)) he
  obtain ⟨g,hg,n,u,hu,c,hc,div,old',fresh',comm,_,left,right⟩ :=
    coupled_transition b b' T T' S hs ht ht' hold hold' A B ρ hab hr M hm hη
  let L := refTail J d (n+2) c (fun _ => d) ρ
  have hl : Good L ‖ρ‖ := ref_tail_good _ _ _ _ _ hr.le
  have run (p : Basis (J × Fin d) ℂ (X → ℂ)) (R : Op X) (hp : Extends p R)
      (ho : Good R (3/2)) (ok : Accurate p R A B ρ n hg hr hc hu η) :
      Accurate p R A B ρ n hg hr hc hu ε ∧
      Stable (geometric p A B ρ n hg hr hc hu).Y (paired R L) d ε := by
    obtain ⟨nil,step,global,aff⟩ := ok
    refine ⟨⟨nil,Bound.mono step lt.le,global,aff.mono lt.le⟩,?_⟩
    rw [geometric_ref p A B ρ hg hr hc hu R hp n] at step
    exact stable_of_range _ _ _ _ (est _ _ _ (paired_good ho hl) step)
  obtain ⟨ok,h⟩ := run b T ht hold left
  obtain ⟨ok',h'⟩ := run b' T' ht' hold' right
  exact ⟨g,hg,n,u,hu,c,hc,div,old',fresh',comm,hl,geometric_ref b A B ρ hg hr hc hu T ht n,
    geometric_ref b' A B ρ hg hr hc hu T' ht' n,ok,ok',h,h'⟩

#print axioms real_poly
#print axioms real_budget
#print axioms poly_transition
end OrbitRows.Build
