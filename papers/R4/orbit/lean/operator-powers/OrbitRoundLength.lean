import OrbitRound
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Round

/-- Chosen using only the round number and the first index of the
finite-exponent batch, before any representative exponents are chosen. -/
def small (r N : ℕ) : ℝ := (1/2:ℝ)^r / 2^N

theorem positive (r N : ℕ) : 0 < small r N := by unfold small; positivity

theorem paid (r N : ℕ) : small r N * 2^N = (1/2:ℝ)^r :=
  div_mul_cancel₀ _ (by positivity)

theorem tiny {r : ℕ} (hr : 0 < r) (N : ℕ) : small r N < 1 := by
  apply lt_of_le_of_lt (le_mul_of_one_le_right (positive r N).le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := N)))
  rw [paid]
  exact pow_lt_one₀ (by norm_num) (by norm_num) hr.ne'

def duration (a p : ℝ) : ℕ := ⌈(1/a)^p⌉₊

theorem duration_pos {a : ℝ} (ha : 0 < a) (p : ℝ) : 0 < duration a p :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)

theorem duration_mono {a : ℝ} (ha : 0 < a) (h : a ≤ 1) : Monotone (duration a) :=
  fun _ _ le => Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le
    ((one_le_div ha).mpr h) le)

theorem mass {a p : ℝ} (ha : 0 < a) (h : a ≤ 1) (hp : 1 ≤ p) :
    1 ≤ duration a p * a^p ∧ duration a p * a^p ≤ 2 := by
  have pos := Real.rpow_pos_of_pos ha p
  have cap := Real.rpow_le_one ha.le h (zero_le_one.trans hp)
  have eq : (1/a)^p * a^p = 1 := by
    rw [one_div,Real.inv_rpow ha.le,inv_mul_cancel₀ pos.ne']
  refine ⟨eq.ge.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) pos.le),?_⟩
  have upper := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
    (Real.rpow_nonneg (by positivity : 0 ≤ 1/a) p)).le pos.le
  rw [add_mul,eq,one_mul] at upper
  exact upper.trans (by linarith)

theorem natural (a : ℝ) (r : ℕ) : duration a r = ⌈(1/a)^r⌉₊ := by
  rw [duration,Real.rpow_natCast]

#print axioms positive
#print axioms paid
#print axioms tiny
#print axioms duration_pos
#print axioms duration_mono
#print axioms mass
#print axioms natural
end OrbitSeq.Round
