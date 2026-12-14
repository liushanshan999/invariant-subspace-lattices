import OrbitInsertError
import OrbitRead

set_option autoImplicit false
noncomputable section
namespace OrbitInsert
open OrbitRows JoinPrice JoinInterpolation Finset Module
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem scale_budget (C E : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ R : ℝ, 2 < R ∧ C * R⁻¹ ≤ δ/2 ∧ E * (2/R) ≤ δ/2 := by
  obtain ⟨R,hr⟩ := exists_gt (max 2 (max (C / (δ/2)) (E*2 / (δ/2))))
  have h2 := (max_lt_iff.mp hr).1
  obtain ⟨ha,hb⟩ := max_lt_iff.mp (max_lt_iff.mp hr).2
  have hp : 0 < R := by linarith
  refine ⟨R,h2,?_,?_⟩
  · rw [← div_eq_mul_inv,div_le_iff₀ hp,mul_comm]
    exact ((div_lt_iff₀ (half_pos hd)).mp ha).le
  · rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm (δ/2)]
    exact ((div_lt_iff₀ (half_pos hd)).mp hb).le

theorem apply_estimate (u : ι → ℂ) (I : Finset ℕ) (hi : ∀ l ∈ I, Fintype.card ι ≤ l)
    {K R δ C : ℝ} (hk : 0 ≤ K) (hr : 2 < R) (hc : bill u I C * R⁻¹ ≤ δ/2)
    (he : expense u I (1+K) C * (2/R) ≤ δ/2) (t : ℕ → ι → ℂ)
    {M : ℝ} (hm : 0 ≤ M) (ht : ∀ l ∈ I, ∀ i, ‖t l i‖ ≤ M*C)
    {X : Type} [Fintype X] [DecidableEq X] (W D Z : Op X) {P : ℕ} (hp : 0 < P)
    (hd : Good D K) (hz : Good Z K) (hwd : Good (W-D) (2/R))
    (hyz : Good ((R : ℂ)⁻¹ • W^P - Z) (2/R)) :
    (∑ j ∈ degrees I (Fintype.card ι) P, ‖coeffMap u R P I t j‖) ≤ M*(δ/2) ∧
    Good (evalLift u t R P I W - model u t I D Z) (M*(δ/2)) := by
  have hpos : 0 < R := by linarith
  have hnorm : ‖(R : ℂ)‖ = R := (Complex.norm_real _).trans (Real.norm_of_nonneg hpos.le)
  have hstep : 2/R ≤ 1 := (div_le_one hpos).mpr hr.le
  have lift {U V : Op X} (hu : Good (U-V) (2/R)) (hv : Good V K) : Good U (1+K) := by
    have hh := hu.plus hv
    rw [sub_add_cancel] at hh
    exact Bound.mono hh (add_le_add_right hstep _)
  have up : K ≤ 1 + K := le_add_of_nonneg_left zero_le_one
  constructor
  · have b := small_coeff u t R P I (by rw [hnorm]; linarith) ht
    rw [hnorm,show bill u I (M*C) = M * bill u I C by simp only [bill,mul_sum,mul_assoc],mul_assoc] at b
    exact b.trans (mul_le_mul_of_nonneg_left hc hm)
  · rw [expand u t R hp I hi W]
    have e := estimate u t I ht (add_nonneg zero_le_one hk) (by positivity : 0 ≤ 2/R)
      (lift hwd hd) (lift hyz hz) (Bound.mono hd up) (Bound.mono hz up) hwd hyz
    have eq : expense u I (1+K) (M*C) = M * expense u I (1+K) C := by
      unfold expense
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      simp only [mul_assoc]
    rw [eq,mul_assoc] at e
    exact Bound.mono e (mul_le_mul_of_nonneg_left he hm)

#print axioms scale_budget
#print axioms apply_estimate
end OrbitInsert
