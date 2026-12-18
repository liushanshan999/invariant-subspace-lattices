import OrbitFieldRegular

set_option autoImplicit false
noncomputable section
namespace OrbitField
variable {E R : Type*} [PseudoMetricSpace E] [NormedCommRing R] [NormedAlgebra ℝ R]

/-- `w j` is the prefix of length j. On the part where the new
coefficient is separated from zero we use a regularized inverse of the
remaining factor `u`. No inverse of the shift `s` is required. -/
structure Ladder (s : R) (Z : E → R) (w : ℕ → E → R) (k : ℕ) : Prop where
  zero : ∀ x, w 0 x = 0
  prefixLip : ∀ j ≤ k, Regular (w j)
  pivot : ∀ j ≤ k, ∀ τ : ℝ, 0 < τ → ∃ u g : E → R, Regular u ∧ Regular g ∧
    (∀ x, Z x = w j x + s^j * u x) ∧
    ∀ x, τ ≤ ‖w (j+1) x‖ → ‖w j x‖ ≤ τ/2 → g x * u x = 1

omit [NormedAlgebra ℝ R] in
theorem factor {s : R} {B k N : ℕ} (hn : B+2*k ≤ N)
    (D g u : R) (hg : D ≠ 0 → g*u = 1) :
    (s^B * (s^(N-(B+2*k)) * D * g^2)) * (s^k * u)^2 = s^N * D := by
  by_cases hd : D = 0
  · simp [hd]
  calc
    _ = s^(B+2*k+(N-(B+2*k))) * D * (g*u)^2 := by
      rw [pow_add,pow_add,mul_comm 2 k,pow_mul]
      ring
    _ = _ := by rw [Nat.add_sub_of_le hn,hg hd,one_pow,mul_one]

omit [PseudoMetricSpace E] in
theorem rest_factor (a : R) (D w : E → R) (r : ℝ) (x : E) :
    rest r (fun z => a * D z) w x = a * rest r D w x := by
  rw [rest,rest,mul_sub,mul_smul_comm]

omit [PseudoMetricSpace E] in
theorem patch_factor (a : R) (L v w : E → R) (r : ℝ) (x : E) :
    patch r (fun z => a * L z) v w x = a * patch r L v w x := by
  rw [patch,patch,mul_assoc,mul_smul_comm]

#print axioms factor
#print axioms rest_factor
#print axioms patch_factor
end OrbitField
