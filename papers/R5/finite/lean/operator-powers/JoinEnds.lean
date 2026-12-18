import JoinSlots

set_option autoImplicit false
noncomputable section
namespace JoinEnds
open JoinSlots
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]

def delta (n : ℕ) (U V : K →L[ℂ] K) : Slots K n →L[ℂ] Slots K n :=
  diag U (mask n 1 0) + diag V (mask n 0 1)

theorem delta_apply (n : ℕ) (U V : K →L[ℂ] K) (v : Slots K n) (j : Fin (n+1)) :
    delta n U V v j = if j = 0 then U (v j) else if j = Fin.last n then V (v j) else 0 := by
  simp only [delta, ContinuousLinearMap.add_apply, PiLp.add_apply, diag_apply, mask]
  split
  · simp
  · split <;> simp

theorem delta_ball (n : ℕ) {U V : K →L[ℂ] K} (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) :
    ‖delta n U V‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [delta_apply]
  split
  · exact (U.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hu (norm_nonneg (v j)))
  · split
    · exact (V.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hv (norm_nonneg (v j)))
    · simp

theorem delta_sum (n : ℕ) (T : K →L[ℂ] K) (I : Finset ℕ) (u v : ℕ → ℂ) :
    (∑ e ∈ I, diag (T^e) (mask n (u e) (v e))) =
      delta n (∑ e ∈ I, u e • T^e) (∑ e ∈ I, v e • T^e) := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro j
  rw [delta_apply, ContinuousLinearMap.sum_apply]
  let p := PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin (n+1) => K) j
  change p (∑ e ∈ I, diag (T^e) (mask n (u e) (v e)) x) = _
  rw [map_sum]
  simp only [p, PiLp.proj_apply, diag_apply, mask,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  split <;> simp_all

#print axioms delta_apply
#print axioms delta_ball
#print axioms delta_sum
end JoinEnds
