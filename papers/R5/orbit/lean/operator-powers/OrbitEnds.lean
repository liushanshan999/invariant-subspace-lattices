import OrbitScaleInsert

set_option autoImplicit false
noncomputable section
namespace OrbitInsert
open OrbitRows JoinPrice JoinInterpolation Finset Module
variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X] {d : ℕ}

/-- The scaling is chosen before the gap length, ambient space, endpoint
operators or target. In both coordinate systems use exactly this linear map. -/
theorem uniform_ends (b : Basis (J × Fin d) ℂ (X → ℂ)) (hd : 0 < d)
    {K δ : ℝ} (hk : 0 ≤ K) (hδ : 0 < δ) :
    let B := Fintype.card (J × Bool)
    let I := Ico B d
    let u := nodes (ι := J)
    ∃ R : ℝ, 2 < R ∧ ∀ P : ℕ, 0 < P →
    let S := degrees I B P
    let L := (coeffMap u R P I).comp (readMap b hd)
    (∀ j ∈ S, P ≤ j ∧ j < d*P) ∧
    ∀ (U : Bool → Op X) (M : ℝ), 0 ≤ M → (∀ k, Good (U k) M) →
      (∑ j ∈ S, ‖L U j‖) ≤ M*(δ/2) ∧
      ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (W D V : Op Z), Good D K → Good V K →
        Good (W-D) (2/R) → Good ((R : ℂ)⁻¹ • W^P - V) (2/R) →
        Good ((∑ j ∈ S, L U j • W^j) - model u (readMap b hd U) I D V) (M*(δ/2)) := by
  intro B I u
  obtain ⟨R,hr,hc,he⟩ := scale_budget (bill u I (oldCost b)) (expense u I (1+K) (oldCost b)) hδ
  refine ⟨R,hr,?_⟩
  intro P hp S L
  have guard (l : ℕ) (hl : l ∈ I) : B ≤ l ∧ l < d := mem_Ico.mp hl
  refine ⟨band hp guard,?_⟩
  intro U M hm hu
  have ht (l : ℕ) (_ : l ∈ I) (i : J × Bool) := read_bound b hd U hm hu l i
  have hr1 : 0 < R := by linarith
  constructor
  · have hw : ‖(R : ℂ)‖ = R := (Complex.norm_real _).trans (Real.norm_of_nonneg hr1.le)
    have h := small_coeff u _ R P I (by rw [hw]; linarith) ht
    rw [hw,show bill u I (M*oldCost b) = M * bill u I (oldCost b) by
      simp only [bill,mul_sum,mul_assoc],mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_left hc hm)
  · intro Z _ _ W D V hD hV hw hv
    exact (apply_estimate u I (fun l h => (guard l h).1) hk hr hc he _ hm ht W D V hp
      hD hV hw hv).2

#print axioms uniform_ends
#check @uniform_ends
end OrbitInsert
