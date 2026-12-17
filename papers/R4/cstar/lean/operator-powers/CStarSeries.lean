import CStarRecutStart

set_option autoImplicit false
noncomputable section
namespace Recut
open Filter Topology
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

def term (x e : A) (n : ℕ) := star (x ^ n) * e * x ^ n

theorem series (a e : A) (hr : spectralRadius ℂ a = 0) {s : ℝ} (hs : 0 < s) :
    Summable (term (s⁻¹ • a) e) := by
  have h := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a
  rw [hr] at h
  apply Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left ‖e‖)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hs)))] with n hn hlt
  have hroot := (ENNReal.ofReal_lt_ofReal_iff (half_pos hs)).mp hlt
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp := pow_lt_pow_left₀ hroot (Real.rpow_nonneg (norm_nonneg _) _) hn.ne'
  rw [← Real.rpow_mul_natCast (norm_nonneg _),one_div,inv_mul_cancel₀ hn',Real.rpow_one] at hp
  have hx : ‖(s⁻¹ • a) ^ n‖ ≤ (1/2 : ℝ)^n := by
    rw [smul_pow, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (s⁻¹)^n),
      inv_pow, inv_mul_le_iff₀ (pow_pos hs n), ← mul_pow, mul_one_div]
    exact hp.le
  have hx1 := hx.trans (pow_le_one₀ (by norm_num) (by norm_num))
  unfold term
  apply (norm_mul_le _ _).trans
  refine mul_le_mul ?_ hx (norm_nonneg _) (norm_nonneg _)
  apply (norm_mul_le _ _).trans
  rw [norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _) hx1

theorem series_shift (x e : A) (h : Summable (term x e)) :
    ∑' n, term x e n = e + star x * (∑' n, term x e n) * x := by
  conv_lhs => rw [h.tsum_eq_zero_add]
  rw [← h.tsum_mul_left, ← (h.mul_left (star x)).tsum_mul_right]
  simp only [term,pow_zero,star_one,one_mul,mul_one,pow_succ,star_mul,mul_assoc]

theorem series_kernel (π : A →⋆ₐ[ℂ] B) (x e : A) (h : Summable (term x e)) (he : π e = 0) :
    π (∑' n, term x e n) = 0 := by
  have hπ : LipschitzWith 1 π := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm,map_sub] using
      NonUnitalStarAlgHom.norm_apply_le π (a-b)
  have m := h.hasSum.map π hπ.continuous
  have eq : π ∘ term x e = fun _ => 0 := by funext n; simp [term,he]
  rw [eq] at m
  exact m.unique hasSum_zero

#print axioms series
#print axioms series_shift
#print axioms series_kernel
end Recut
