import JoinRepeat

set_option autoImplicit false
noncomputable section
namespace JoinStable
open JoinSlots JoinLayer JoinColourLift JoinEnds

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Adding a zero block respects positive powers even if the identity is not preserved. -/
theorem transport (R : (E →L[ℂ] E) →ₗᵢ[ℂ] (H →L[ℂ] H))
    (hm : ∀ A B, R (A * B) = R A * R B) (T : E →L[ℂ] E)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, 0 < j) (c : ℕ → ℂ) :
    R (∑ j ∈ J, c j • T^j) = ∑ j ∈ J, c j • (R T)^j := by
  have hp (j : ℕ) : R (T^(j+1)) = (R T)^(j+1) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ T (j+1), hm, ih, ← pow_succ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hJ j hj).ne'
  rw [map_smul, hp]

private theorem powers {T U : H →L[ℂ] H} (ht : ‖T‖ ≤ 1) (hu : ‖U‖ ≤ 1) (j : ℕ) :
    ‖T^j-U^j‖ ≤ (j:ℝ)*‖T-U‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hz : j = 0
    · simp [hz]
    have hn : ‖U^j‖ ≤ 1 :=
      (norm_pow_le' U (Nat.pos_of_ne_zero hz)).trans (pow_le_one₀ (norm_nonneg _) hu)
    have he : T^(j+1)-U^(j+1) = (T^j-U^j)*T + U^j*(T-U) := by
      rw [pow_succ, pow_succ, sub_mul, mul_sub, sub_add_sub_cancel]
    rw [he, Nat.cast_succ, add_mul, one_mul]
    apply (norm_add_le _ _).trans
    exact add_le_add
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ht).trans ih))
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn))

theorem drift {T U : H →L[ℂ] H} (ht : ‖T‖ ≤ 1) (hu : ‖U‖ ≤ 1)
    (J : Finset ℕ) (c : ℕ → ℂ) {C : ℝ} (hc : (∑ j ∈ J, ‖c j‖ * (j:ℝ)) ≤ C) :
    ‖(∑ j ∈ J, c j • T^j) - (∑ j ∈ J, c j • U^j)‖ ≤ C * ‖T-U‖ := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (powers ht hu j) (norm_nonneg _)

variable {ι : Type} [Fintype ι] [Nonempty ι] {F : ι → Type}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
  {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] {d n : ℕ}
  {p : Layer F K d} {W : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n} {γ δ : ℝ}

/-- The tolerance, support and price are fixed even before the new coordinates are chosen. -/
theorem stable (h : p.Lifted W γ (δ/4)) (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ J : Finset ℕ, (∀ j ∈ J, B ι ≤ j) ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
        (R : (Slots K n →L[ℂ] Slots K n) →ₗᵢ[ℂ] (H →L[ℂ] H)),
      (∀ A B, R (A * B) = R A * R B) → ∀ S : H →L[ℂ] H, ‖S‖ ≤ 1 →
      ‖S - R (p.assembled W)‖ < η →
      ∀ U, p.Allowed U → ∀ V, p.Allowed V → ∃ c : ℕ → ℂ,
        (∑ j ∈ J, ‖c j‖ * (j:ℝ)) ≤ C ∧ ‖∑ j ∈ J, c j • S^j‖ ≤ 1 ∧
        ‖(∑ j ∈ J, c j • S^j) - R (delta n U V)‖ < δ := by
  obtain ⟨J,hJ,C,hC,fit⟩ := h.fit
  obtain ⟨η,hη,hsmall⟩ := exists_pos_mul_lt (show 0 < δ/4 by positivity) C
  refine ⟨η,hη,J,hJ,C,hC,?_⟩
  intro H _ _ R hm S hS hs U hU V hV
  obtain ⟨c,hc,_,herr⟩ := fit U hU V hV
  refine JoinNormalize.normalize _ _ J c hd (by rw [R.norm_map]; exact delta_ball n hU.1 hV.1) hc ?_
  have ht : ‖R (p.assembled W)‖ ≤ 1 := by rw [R.norm_map]; exact h.strict.le
  have h1 := (drift hS ht J c hc).trans_lt
    ((mul_le_mul_of_nonneg_left hs.le hC).trans_lt hsmall)
  have h2 : ‖(∑ j ∈ J, c j • (R (p.assembled W))^j) - R (delta n U V)‖ < δ/4 := by
    rw [← transport R hm _ J (fun j hj => Fintype.card_pos.trans_le (hJ j hj)), ← map_sub,
      R.norm_map]
    exact herr
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ j ∈ J, c j • (R (p.assembled W))^j) _).trans_lt ?_
  linarith only [h1,h2]

theorem reuse (h : p.Lifted W γ (δ/4)) (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ J : Finset ℕ, (∀ j ∈ J, B ι ≤ j) ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
        (R : (Slots K n →L[ℂ] Slots K n) →ₗᵢ[ℂ] (H →L[ℂ] H)),
      (∀ A B, R (A * B) = R A * R B) →
      ∀ {G : ι → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
        {m : ℕ} (q : Layer G H m), ‖q.S - R (p.assembled W)‖ < η →
      ∀ U, p.Allowed U → ∀ V, p.Allowed V → ∃ c : ℕ → ℂ,
        (∑ j ∈ J, ‖c j‖ * (j:ℝ)) ≤ C ∧ q.Allowed (∑ j ∈ J, c j • q.S^j) ∧
        ‖(∑ j ∈ J, c j • q.S^j) - R (delta n U V)‖ < δ := by
  obtain ⟨η,hη,J,hJ,C,hC,fit⟩ := stable h hd
  refine ⟨η,hη,J,hJ,C,hC,?_⟩
  intro H _ _ R hm G _ _ m q hq U hU V hV
  obtain ⟨c,hc,hball,herr⟩ := fit R hm q.S q.strict.le hq U hU V hV
  exact ⟨c,hc,q.polynomial J hJ c hball,herr⟩

#print axioms transport
#print axioms drift
#print axioms stable
#print axioms reuse
#check @reuse
end JoinStable
