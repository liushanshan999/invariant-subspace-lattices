import CStarAdvance

set_option autoImplicit false
noncomputable section
namespace Recut
open Filter Topology
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

theorem open_bound (π : A →⋆ₐ[ℂ] B) (surj : Function.Surjective π) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : B, ∃ x : A, π x = b ∧ ‖x‖ ≤ K * ‖b‖ := by
  let f := π.toAlgHom.toLinearMap.mkContinuous 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le π x).trans (one_mul _).symm.le
  exact f.exists_preimage_norm_le surj

theorem square_powers (V : A) (h : IsSelfAdjoint V) (n : ℕ) :
    ‖V ^ (2^n)‖ = ‖V‖ ^ (2^n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, sq, sq, ← ih,
      ← CStarRing.norm_star_mul_self, (h.pow _).star_eq]

theorem compare_powers (V H : A) (hv : 1 ≤ ‖V‖) {D : ℝ} (hd : 0 ≤ D) (hd' : D < 1)
    (p : ℕ) (h : ∀ i < p, ‖H^i * (V-H)‖ ≤ (1-D)/2 * D^i) :
    ‖V^p-H^p‖ ≤ ((1-D^p)/2) * ‖V‖^p := by
  induction p with
  | zero => simp
  | succ k ih =>
    have hx := ih fun i hi => h i (by omega)
    rw [pow_succ,pow_succ,pow_succ,pow_succ,
      show V^k*V-H^k*H=(V^k-H^k)*V+H^k*(V-H) by rw [sub_mul,mul_sub]; abel]
    have ht := (h k (by omega)).trans (le_mul_of_one_le_right
      (mul_nonneg (by linarith) (pow_nonneg hd _)) (one_le_pow₀ hv (n := k+1)))
    apply (norm_add_le _ _).trans
    apply (add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) ht).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

#print axioms open_bound
#print axioms square_powers
#print axioms compare_powers
end Recut
