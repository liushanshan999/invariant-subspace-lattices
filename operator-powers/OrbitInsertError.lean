import OrbitEvaluate

set_option autoImplicit false
noncomputable section
namespace OrbitInsert
open OrbitRows JoinPrice JoinInterpolation Finset
variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]

def factor (K : ℝ) (a s : ℕ) := cost K a * K^s + K^a * cost K s

theorem product {W Y D Z : Op X} {K η : ℝ}
    (hw : Good W K) (hy : Good Y K) (hd : Good D K) (hz : Good Z K)
    (hwd : Good (W-D) η) (hyz : Good (Y-Z) η) (a s : ℕ) :
    Good (W^a * Y^s - D^a * Z^s) (factor K a s * η) := by
  have h := ((difference hw hd hwd a).times (hy.power s)).plus
    ((hd.power a).times (difference hy hz hyz s))
  rw [sub_mul,mul_sub,sub_add_sub_cancel] at h
  rw [factor,add_mul,mul_right_comm (cost K a),mul_assoc (K^a)]
  exact h

def expense (u : ι → ℂ) (I : Finset ℕ) (K M : ℝ) :=
  ∑ l ∈ I, ∑ s ∈ slots (Fintype.card ι),
    (M * ∑ i, ‖(cardPoly u i).coeff s‖) * factor K (l-s) s

theorem estimate (u : ι → ℂ) (t : ℕ → ι → ℂ) (I : Finset ℕ) {M K η : ℝ}
    (ht : ∀ l ∈ I, ∀ i, ‖t l i‖ ≤ M) (hk : 0 ≤ K) (he : 0 ≤ η)
    {W Y D Z : Op X} (hw : Good W K) (hy : Good Y K) (hd : Good D K) (hz : Good Z K)
    (hwd : Good (W-D) η) (hyz : Good (Y-Z) η) :
    Good (model u t I W Y - model u t I D Z) (expense u I K M * η) := by
  have hn (i : ℕ) : 0 ≤ cost K i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [cost]; positivity
  rw [model,model,← sum_sub_distrib,expense,sum_mul]
  apply Good.sum_bound
  intro l hl
  rw [← sum_sub_distrib,sum_mul]
  apply Good.sum_bound
  intro s hs
  have eq : weights u (t l) s • (W ^ (l-s) * Y ^ s) - weights u (t l) s • (D ^ (l-s) * Z ^ s) =
      weights u (t l) s • ((W ^ (l-s) * Y ^ s) - (D ^ (l-s) * Z ^ s)) := by rw [smul_sub]
  rw [eq]
  have pos : 0 ≤ factor K (l-s) s := add_nonneg (mul_nonneg (hn _) (pow_nonneg hk _))
    (mul_nonneg (pow_nonneg hk _) (hn _))
  exact Bound.mono (Bound.scale (product hw hy hd hz hwd hyz (l-s) s) (weights u (t l) s))
    (by simpa [mul_assoc] using
      mul_le_mul_of_nonneg_right (weight_bound u (t l) s (ht l hl)) (mul_nonneg pos he))

#print axioms product
#print axioms estimate
end OrbitInsert
