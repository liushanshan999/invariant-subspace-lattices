import OrbitFieldSeries

set_option autoImplicit false
noncomputable section
namespace OrbitField
open Finset
variable {E R : Type*} [PseudoMetricSpace E] [NormedCommRing R]
    [NormedAlgebra ℂ R] [NormOneClass R]
    (s : R) (z : ℕ → E → ℂ)

def pre (n : ℕ) (x : E) := ∑ i ∈ range n, s^i * algebraMap ℂ R (z i x)

def high (j m : ℕ) (x : E) := ∑ i ∈ range m, s^i * algebraMap ℂ R (z (j+i) x)

omit [PseudoMetricSpace E] [NormOneClass R] in
theorem pre_split (x : E) (j m : ℕ) :
    pre s z (j+m) x = pre s z j x + s^j * high s z j m x := by
  rw [pre,pre,high,sum_range_add,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_add,mul_assoc]

omit [PseudoMetricSpace E] [NormOneClass R] in
theorem high_first (x : E) (j m : ℕ) :
    high s z j (m+1) x = algebraMap ℂ R (z j x) + s * high s z (j+1) m x := by
  rw [high,high,sum_range_succ',mul_sum,add_comm]
  simp only [pow_zero,one_mul,add_zero]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [pow_succ',mul_assoc,show j+(i+1) = j+1+i by omega]

theorem pre_regular {d : ℕ} (hz : ∀ i < d, Regular (z i)) (j : ℕ) (hj : j ≤ d) :
    Regular (pre s z j) :=
  Regular.sum (fun i x => s^i * algebraMap ℂ R (z i x)) j
    (fun i hi => (const _).mul (hz i (hi.trans_le hj)).embed)

theorem high_regular {d : ℕ} (hz : ∀ i < d, Regular (z i)) (j m : ℕ) (hj : j+m ≤ d) :
    Regular (high s z j m) :=
  Regular.sum (fun i x => s^i * algebraMap ℂ R (z (j+i) x)) m
    (fun i _ => (const _).mul (hz (j+i) (by omega)).embed)

omit [PseudoMetricSpace E] in
theorem next_large (x : E) (j : ℕ) {τ : ℝ}
    (h : τ ≤ ‖pre s z (j+1) x‖) (small : ‖pre s z j x‖ ≤ τ/2) :
    2*(τ/(4*(1+‖s^j‖))) ≤ ‖z j x‖ := by
  have eq : pre s z (j+1) x = pre s z j x + s^j * algebraMap ℂ R (z j x) :=
    sum_range_succ _ _
  rw [eq] at h
  have big := h.trans ((norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _)))
  rw [norm_algebraMap'] at big
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [big,small,norm_nonneg (z j x)]

#print axioms pre_split
#print axioms high_first
#print axioms pre_regular
#print axioms high_regular
#print axioms next_large
end OrbitField
