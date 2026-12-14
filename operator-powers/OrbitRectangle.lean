import OrbitReturn

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Build
open Module Finset Layout
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X] {d : ℕ}

/-- Select the parameters before specifying a basis. Any padded basis
with the same two bounds works, including a second coordinate system. -/
theorem rectangle_uniform (J : Type) [Fintype J] [DecidableEq J] (d : ℕ) (A B ρ : ℂ)
    (hab : ‖A‖ + ‖B‖ ≤ 2) (hr : 1 < ‖ρ‖) {g : ℝ} (hg : 0 < g)
    (M : ℕ) (hM : 0 < M) {ε : ℝ} (he : 0 < ε) {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) :
    ∃ n : ℕ, ∃ u : ℝ, ∃ hu : 0 < u, ∃ c : ℕ, ∃ hc : d+2 < c, M ∣ c ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (b : Basis (J × Fin d) ℂ (X → ℂ)),
      let l := geometric b A B ρ n hg hr hc hu
      (∀ j, mass (l.base j) ≤ L ∧ price l.base j ≤ P) →
      l.Y ^ ((n+2)*c) = 0 ∧ Good (l.Y-l.D) ε ∧
      Bound (fun i : J × Fin d => (l.Y ^ c)
        (unitCol (freshIndex X J hc n n (.inl i)))) 6 := by
  have hl : 0 ≤ L := zero_le_one.trans hL
  let C := L + Fintype.card ((J × Fin d) ⊕ J) * L
  have cp : 0 ≤ C := by unfold C; positivity
  obtain ⟨n,wide⟩ := choose_rows C hg
  let R := max (‖ρ‖^(d+1)) (‖ρ‖^d/g)
  let K := g * 4^n
  let H := 1 + g⁻¹ * (1 + (‖A‖ + ‖B‖))
  let V := heights L (K*L) (‖A‖+‖B‖) (n+2)
  obtain ⟨u,hu,small,late⟩ := scale_then_length hr he
    (Fintype.card J * ((n+2 : ℕ):ℝ)) P H R L V
  obtain ⟨c,hc,div,ok⟩ := multiple_length late d M hM
  refine ⟨n,u,hu,c,hc,div,?_⟩
  intro X _ _ b l hb
  have un : ‖l.u‖ = u := (Complex.norm_real u).trans (Real.norm_of_nonneg hu.le)
  have gn (j : ℕ) : ‖l.g j‖ = g * 4^(min j n) :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (by positivity))
  have ctrl : l.Control d L R K g⁻¹ := by
    refine ⟨hl,hr,le_max_left _ _,by rw [un]; exact small, fun _ => le_rfl,
      fun _ => Nat.le_succ _,fun _ => Or.inr le_rfl,?_,?_,?_⟩
    · intro j
      rw [gn]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (min_le_right j n)) hg.le
    · intro j
      rw [norm_inv,gn]
      exact inv_anti₀ hg (le_mul_of_one_le_right hg.le
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)))
    · intro a j i
      rw [Layout.atom]
      split
      · split
        · exact (hb _).1
        · rw [mass_zero]; exact hl
      · rw [mass_zero]; exact hl
  have start : Bound (fun r => l.h (color r) 0 (number J d r)) C := by
    apply total_bound hl
    intro r
    have h : number J d r ≤ d+1 := by
      cases r with
      | inl i => exact i.2.isLt.le.trans (Nat.le_succ _)
      | inr _ => exact Nat.le_succ _
    exact ctrl.height _ h
  refine ⟨l.nil (by omega),?_,?_⟩
  · refine Bound.mono (ctrl.direct (zero_le_one.trans hP) (fun i => (hb i).2)) ?_
    rw [un, ← mul_assoc (Fintype.card J : ℝ) ((n+2 : ℕ):ℝ)]
    exact ok.le
  · refine terminal l (fun _ => rfl) hab cp hg wide start (freshIndex X J hc n)
      (fun k hk => fresh b A B ρ hg hr hc hu k hk) ?_ ?_
    · intro k hk
      change ((g * 4^(min k n) : ℝ) : ℂ) = _
      rw [min_eq_left hk]
    · rw [norm_mul,un,norm_pow]
      change u * ‖ρ‖^d ≤ g
      have h := (mul_le_mul_of_nonneg_left (le_max_right (‖ρ‖^(d+1)) (‖ρ‖^d/g))
        hu.le).trans small
      rw [← mul_div_assoc, div_le_one hg] at h
      exact h

/-- Fix the starting gain and the old basis. The row count and length
are chosen in that order. The SAME nilpotent shift satisfies the
one-step perturbation budget and the terminal power estimate. -/
theorem rectangle_step (b : Basis (J × Fin d) ℂ (X → ℂ)) (A B ρ : ℂ)
    (hab : ‖A‖ + ‖B‖ ≤ 2) (hr : 1 < ‖ρ‖) {g : ℝ} (hg : 0 < g)
    (M : ℕ) (hM : 0 < M) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, ∃ u : ℝ, ∃ hu : 0 < u, ∃ c : ℕ, ∃ hc : d+2 < c, M ∣ c ∧
      let l := geometric b A B ρ n hg hr hc hu
      l.Y ^ ((n+2)*c) = 0 ∧ Good (l.Y-l.D) ε ∧
      Bound (fun i : J × Fin d => (l.Y ^ c)
        (unitCol (freshIndex X J hc n n (.inl i)))) 6 := by
  obtain ⟨L,P,hL,hP,uniform⟩ := pad_uniform b
  obtain ⟨n,u,hu,c,hc,div,all⟩ := rectangle_uniform J d A B ρ hab hr hg M hM he hL hP
  exact ⟨n,u,hu,c,hc,div,all X b (uniform _ _ (labels (by omega : 0 < n+2) hc))⟩

#print axioms rectangle_uniform
#print axioms rectangle_step
#check @rectangle_step
end OrbitRows.Build
