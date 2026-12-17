import CStarRow

/-! A finite Lyapunov weight. A single contracting power suffices;
no convergence of a series of positive operators is required. -/

set_option autoImplicit false
noncomputable section
namespace CStarRamp
open Filter Topology Finset
variable {A : Type*} [CStarAlgebra A]

theorem contractive_power (a : A) (s : ℝ) (hs : 0 < s)
    (hr : spectralRadius ℂ a < ENNReal.ofReal s) :
    ∃ n : ℕ, 0 < n ∧ ‖(s⁻¹ • a) ^ n‖ ≤ 1 := by
  have h := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a
  obtain ⟨n, hn, hlt⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (h.eventually (gt_mem_nhds hr))).exists
  have hroot := (ENNReal.ofReal_lt_ofReal_iff hs).mp hlt
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpow := pow_lt_pow_left₀ hroot (Real.rpow_nonneg (norm_nonneg _) _) hn.ne'
  rw [← Real.rpow_mul_natCast (norm_nonneg _), one_div, inv_mul_cancel₀ hn',
    Real.rpow_one] at hpow
  refine ⟨n, hn, ?_⟩
  rw [smul_pow, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (s⁻¹)^n),
    inv_pow, inv_mul_le_iff₀ (pow_pos hs n), mul_one]
  exact hpow.le

def gram (b : A) (n : ℕ) : A := ∑ k ∈ range n, star (b ^ k) * b ^ k

variable [PartialOrder A] [StarOrderedRing A]

theorem gram_bounds (b : A) (n : ℕ) (hn : 0 < n) (hb : ‖b ^ n‖ ≤ 1) :
    1 ≤ gram b n ∧ star b * gram b n * b ≤ gram b n := by
  have hb' : star (b ^ n) * b ^ n ≤ 1 := by
    rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _),
      CStarRing.norm_star_mul_self]
    exact mul_le_one₀ hb (norm_nonneg _) hb
  have shift : star b * gram b n * b + 1 = gram b n + star (b ^ n) * b ^ n := by
    rw [← show gram b (n+1) = gram b n + star (b ^ n) * b ^ n from sum_range_succ _ n]
    unfold gram
    rw [sum_range_succ', mul_sum, sum_mul]
    simp only [pow_zero, star_one, one_mul, pow_succ, star_mul, mul_assoc]
  constructor
  · cases n with
    | zero => omega
    | succ n =>
      rw [gram, sum_range_succ', pow_zero, star_one, one_mul]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => star_mul_self_nonneg _)
  · exact le_of_add_le_add_right (shift.le.trans (add_le_add_left hb' _))

theorem weight (a : A) (s : ℝ) (hs : 0 < s)
    (hr : spectralRadius ℂ a < ENNReal.ofReal s) :
    ∃ y : A, 1 ≤ y ∧ star a * y * a ≤ (s^2) • y := by
  obtain ⟨n, hn, hb⟩ := contractive_power a s hs hr
  obtain ⟨hy, hc⟩ := gram_bounds _ n hn hb
  refine ⟨_, hy, ?_⟩
  have h := smul_le_smul_of_nonneg_left hc (sq_nonneg s)
  rwa [star_smul, star_trivial, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_smul, mul_assoc (s^2), ← sq, ← mul_pow, mul_inv_cancel₀ hs.ne',
    one_pow, one_smul] at h

#print axioms contractive_power
#print axioms gram_bounds
#print axioms weight
end CStarRamp
