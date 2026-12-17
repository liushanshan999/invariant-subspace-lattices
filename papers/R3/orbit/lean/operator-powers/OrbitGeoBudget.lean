import OrbitBankStage

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Finset

def copyOp (J : Type) [Fintype J] (m l : ℕ) (t : ℂ) : Op ((J × Fin m) × Fin l) :=
  shift (Pi.basisFun ℂ _) (fun _ _ => t)

theorem copy_zero (J : Type) [Fintype J] (m l : ℕ) : copyOp J m l 0 = 0 := by
  apply (Pi.basisFun ℂ ((J × Fin m) × Fin l)).ext
  rintro ⟨a,i⟩
  rw [copyOp,action]
  split <;> simp

/-- In a block perturbation the old action cancels even at exponent zero. -/
theorem paired_stable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (A : Op X) {V W : Op Z} {N : ℕ} {r : ℝ} (hr : 0 ≤ r) (h : Stable V W N r) :
    Stable (paired A V) (paired A W) N r := by
  have zero : Good (0 : Op X) 0 := by simp [Good,Bound,columns]
  constructor
  · intro k hk
    rw [paired_power,paired_power,paired_sub,sub_self]
    simpa only [max_eq_right hr] using paired_good zero (h.1 k hk)
  intro s hs a
  rw [paired_poly,paired_poly,paired_sub,sub_self]
  have pos : 0 ≤ r * ∑ k ∈ s, ‖a k‖ := mul_nonneg hr (sum_nonneg fun _ _ => norm_nonneg _)
  simpa only [max_eq_right pos] using paired_good zero (h.2 s hs a)

/-- A single positive weight works before either old operator is specified. -/
theorem copy_budget (J : Type) [Fintype J] [DecidableEq J] (m l N : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε/2 ∧
      ∀ (X : Type) [Fintype X] [DecidableEq X] (A : Op X),
        Stable (paired A (copyOp J m l t)) (paired A 0) N (ε/2) := by
  let b := Pi.basisFun ℂ ((J × Fin m) × Fin l)
  obtain ⟨t,ht,lt,h,_⟩ := small b b (fun _ _ => 0) N (half_pos he)
  have hz : shift b (fun _ _ => 0) = 0 := copy_zero J m l
  rw [hz] at h
  have eq : patch (fun (_ : J × Fin m) (_ : ℕ) => 0) t = (fun _ _ => (t:ℂ)) := by
    funext a i
    simp [patch]
  rw [eq] at h
  exact ⟨t,ht,lt,fun _ _ _ A => paired_stable A (half_pos he).le h⟩

theorem stable_trans {X : Type} [Fintype X] [DecidableEq X] {A B C : Op X} {N : ℕ}
    {ε : ℝ} (h : Stable A B N (ε/2)) (h' : Stable B C N (ε/2)) : Stable A C N ε := by
  constructor
  · intro k hk
    have p := (h.1 k hk).plus (h'.1 k hk)
    rwa [sub_add_sub_cancel,add_halves] at p
  intro s hs a
  have p := (h.2 s hs a).plus (h'.2 s hs a)
  rwa [sub_add_sub_cancel,← add_mul,add_halves] at p

#print axioms copy_zero
#print axioms paired_stable
#print axioms copy_budget
#print axioms stable_trans
#check @copy_budget
#check @stable_trans
end OrbitRows.Splice.Geo
