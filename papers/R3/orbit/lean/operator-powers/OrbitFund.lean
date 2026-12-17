import OrbitFundBudget

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Fund
open Filter Topology

/-- A reserve `w` for the low powers and a common slack `α` for both
frames. The remaining reserve is independent of the cost of the tests. -/
structure Rates (ε : ℝ) where
  α : ℝ
  w : ℕ → ℝ
  pos : 0 < α
  cap : α ≤ 1/4
  close : (1+α) + w 0 < 1+ε
  positive : ∀ n, 0 < w n
  strict : StrictAnti w
  vanish : Tendsto w atTop (𝓝 0)
  small : w 0 ≤ 1
  initial : w 0 ≤ α/2

def rates {ε : ℝ} (he : 0 < ε) : Rates ε := by
  let α := min (ε/2) (1/4 : ℝ)
  have pos : 0 < α := lt_min (by positivity) (by norm_num)
  have cap : α ≤ 1/4 := min_le_right _ _
  have room : α ≤ ε/2 := min_le_left _ _
  let w := fun n : ℕ => (α/2) * (1/2:ℝ)^n
  have wz : w 0 = α/2 := by simp [w]
  refine ⟨α,w,pos,cap,?_,?_,?_,?_,?_,wz.le⟩
  · rw [wz]
    linarith only [he,room]
  · intro n
    unfold w
    positivity
  · apply strictAnti_nat_of_succ_lt
    intro n
    unfold w
    rw [pow_succ,← mul_assoc]
    exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (α/2)
  rw [wz]
  linarith only [cap]

theorem available {ε : ℝ} (he : 0 < ε) : Nonempty (Rates ε) := ⟨rates he⟩

#print axioms available

namespace Rates
variable {ε : ℝ} (h : Rates ε)

def r (n : ℕ) := 1 + h.α - h.w n

theorem lower (n : ℕ) : 1 + h.α/2 ≤ h.r n := by
  have hw := (h.strict.antitone (Nat.zero_le n)).trans h.initial
  unfold r
  linarith only [hw]

theorem upper (n : ℕ) : h.r n ≤ 1 + h.α := sub_le_self _ (h.positive n).le

theorem limit (n : ℕ) : h.r n < 3/2 := by
  linarith only [h.upper n,h.cap]

theorem step (n : ℕ) : h.r n + (h.w n - h.w (n+1)) = h.r (n+1) := by
  unfold r
  exact sub_add_sub_cancel _ _ _

theorem spend (n : ℕ) : 0 < h.w n - h.w (n+1) :=
  sub_pos.mpr (h.strict (Nat.lt_succ_self n))

#print axioms lower
#print axioms upper
#print axioms limit
#print axioms step
#print axioms spend
end Rates
end OrbitSeq.Fund
