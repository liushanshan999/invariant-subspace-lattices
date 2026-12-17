import JoinLimit

set_option autoImplicit false
noncomputable section
namespace JoinRead
open JoinLimit

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  (e : K →ₗᵢ[ℂ] H)

def pull : H →L[ℂ] K :=
  e.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (LinearMap.range e.toLinearMap).orthogonalProjection

theorem fixed (x : K) : pull e (e x) = x := by
  change e.equivRange.symm ((LinearMap.range e.toLinearMap).orthogonalProjection
    (e.equivRange x : H)) = x
  rw [Submodule.orthogonalProjection_mem_subspace_eq_self, e.equivRange.symm_apply_apply]

theorem bound : ‖pull e‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖e.equivRange.symm ((LinearMap.range e.toLinearMap).orthogonalProjection x)‖ ≤ 1 * ‖x‖
  rw [e.equivRange.symm.norm_map, one_mul]
  exact Submodule.norm_orthogonalProjection_apply_le _ _

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (f : V →ₗᵢ[ℂ] H) (A : K →L[ℂ] V)

def send : Op := f.toContinuousLinearMap.comp (A.comp (pull e))

theorem send_act (x : K) : send e f A (e x) = f (A x) := by
  change f (A (pull e (e x))) = _
  rw [fixed]

theorem send_bound : ‖send e f A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
  change ‖f (A (pull e x))‖ ≤ _
  rw [f.norm_map]
  refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simpa only [one_mul] using (pull e).le_of_opNorm_le (bound e) x

#print axioms fixed
#print axioms bound
#print axioms send_act
#print axioms send_bound
end JoinRead
