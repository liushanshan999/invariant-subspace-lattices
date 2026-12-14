import OrbitSeqDiag
import OrbitSeqMatrix
import OrbitBlock

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open OrbitRows Polynomial Finset
variable (p : Scale) {I : Type} [Fintype I] (i : I ↪ ℕ)

def asPoly (s : Finset ℕ) (c : ℕ → ℂ) : ℂ[X] := ∑ k ∈ s, C (c k) * X^k

theorem lift_sub (U V : Op I) :
    lift p i U - lift p i V = lift p i (U-V) := by
  apply ContinuousLinearMap.ext
  intro x
  change put p i (U (read p i x)) - put p i (V (read p i x)) = _
  rw [← map_sub]
  rfl

theorem lift_cut (U : Op I) (x : Space p) : lift p i U (cut p i x) = lift p i U x :=
  lift_put p i U (read p i x)

/-- Positive exponents ensure that evaluation commutes with zero extension;
the corresponding statement for a nonzero constant polynomial is false. -/
theorem lift_poly (U : Op I) (s : Finset ℕ) (c : ℕ → ℂ) (h : ∀ k ∈ s, 0 < k) :
    aeval (lift p i U) (asPoly s c) = lift p i (poly s c U) := by
  apply ContinuousLinearMap.ext
  intro x
  change aeval (lift p i U) (asPoly s c) x = put p i ((∑ k ∈ s, c k • U^k) (read p i x))
  simp only [asPoly,map_sum,map_mul,map_pow,aeval_C,aeval_X,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.algebraMap_apply,LinearMap.sum_apply,LinearMap.smul_apply,map_smul]
  apply sum_congr rfl
  intro k hk
  rw [lift_power _ _ _ (h k hk)]
  rfl

#print axioms lift_sub
#print axioms lift_cut
#print axioms lift_poly
end OrbitSeq
