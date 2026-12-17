import CStarContinuous
import CStarUnit

set_option autoImplicit false
noncomputable section
namespace CStarRamp
open Set Filter Topology
open scoped CStarAlgebra

variable {B : Type*} [CStarAlgebra B] [Nontrivial B]

/-- The constant path handles all vanishing denominators. Otherwise
multiply the finitely many ratios; taking roots is unnecessary. -/
theorem power_path (b : B) (hr : spectralRadius ℂ b = 0) (K : ℕ) :
    ∃ p : ℝ → B, p 0 = b ∧ ContinuousOn p (Icc 0 1) ∧ CStarPath.LocalOrders p ∧
      ∀ k : ℕ, 0 < k → k ≤ K → ∀ t ∈ Icc (0 : ℝ) 1, ‖p t ^ k‖ ≤ ‖b ^ k‖ := by
  by_cases h : IsNilpotent b
  · obtain ⟨n, hn⟩ := h
    exact ⟨fun _ => b, rfl, continuousOn_const,
      fun _ _ => ⟨n, Eventually.of_forall fun _ => hn⟩, fun _ _ _ _ _ => le_rfl⟩
  letI := CStarAlgebra.spectralOrder B
  letI := CStarAlgebra.spectralOrderedRing B
  obtain ⟨q, hq, cq, oq, _⟩ := raw_path b hr
  let F := Finset.Icc 1 K
  let f := fun (k : ℕ) (t : ℝ) => ‖b ^ k‖ / max ‖b ^ k‖ ‖q t ^ k‖
  let α := fun t => ∏ k ∈ F, f k t
  have pos (k : ℕ) : 0 < ‖b ^ k‖ := norm_pos_iff.mpr fun e => h ⟨k,e⟩
  have den (k : ℕ) (t : ℝ) : 0 < max ‖b ^ k‖ ‖q t ^ k‖ :=
    (pos k).trans_le (le_max_left _ _)
  have flo (t : ℝ) (k : ℕ) : 0 ≤ f k t := (div_pos (pos k) (den k t)).le
  have fhi (t : ℝ) (k : ℕ) : f k t ≤ 1 := (div_le_one (den k t)).mpr (le_max_left _ _)
  have ca : ContinuousOn α (Icc 0 1) := by
    apply continuousOn_finset_prod
    intro k _
    exact continuousOn_const.div (continuousOn_const.sup (cq.pow k).norm)
      fun t _ => (den k t).ne'
  have a0 : α 0 = 1 := Finset.prod_eq_one fun k _ => by
    simp only [f, hq, max_self, div_self (pos k).ne']
  refine ⟨fun t => α t • q t, by simp only [a0, one_smul, hq], ca.smul cq, ?_, ?_⟩
  · intro t ht
    obtain ⟨d, hd⟩ := oq t ht
    refine ⟨d, ?_⟩
    filter_upwards [hd] with u hu
    rw [smul_pow, hu, smul_zero]
  · intro k hk hK t _
    have hm : k ∈ F := Finset.mem_Icc.mpr ⟨hk,hK⟩
    have lo : 0 ≤ α t := Finset.prod_nonneg fun i _ => flo t i
    have le : α t ≤ f k t := by
      unfold α
      rw [← Finset.mul_prod_erase F (fun i => f i t) hm]
      exact mul_le_of_le_one_right (flo t k)
        (Finset.prod_le_one (fun i _ => flo t i) (fun i _ => fhi t i))
    have hpow := (pow_le_of_le_one lo (le.trans (fhi t k)) hk.ne').trans le
    rw [smul_pow, norm_smul, Real.norm_of_nonneg (pow_nonneg lo k)]
    exact (mul_le_mul hpow (le_max_right _ _) (norm_nonneg _) (flo t k)).trans
      (div_mul_cancel₀ _ (den k t).ne').le

/-- Only the fixed-order lift and the relative endpoint step are inputs.
The path, mesh, and limit are constructed here. -/
theorem lift_from_endpoints {A : Type*} [CStarAlgebra A] [Nontrivial A]
    (π : A →ₐ[ℂ] B) (hπ : ∀ x, ‖π x‖ ≤ ‖x‖) (hf : CStarPath.FixedLift π)
    (he : ∀ p : ℝ → B, ContinuousOn p (Icc 0 1) → CStarPath.LocalOrders p →
      CStarPath.Endpoint π p)
    (b : B) (hr : spectralRadius ℂ b = 0) (K : ℕ) :
    ∃ a : A, π a = b ∧ spectralRadius ℂ a = 0 ∧
      ∀ k : ℕ, 0 < k → k ≤ K → ‖a ^ k‖ = ‖b ^ k‖ := by
  obtain ⟨p, h0, cp, op, hpow⟩ := power_path b hr K
  subst b
  obtain ⟨a, ha, ra, _, eq⟩ := CStarPath.exact_powers π hπ cp op hr hf (he p cp op)
  exact ⟨a, ha, ra, fun k hk hK => eq k hk (hpow k hk hK)⟩

#print axioms power_path
#print axioms lift_from_endpoints
end CStarRamp
