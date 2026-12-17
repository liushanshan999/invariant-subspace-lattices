import OrbitSeqStep

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Stages
open OrbitRows Finset
variable {X : Type} [Fintype X] [DecidableEq X] (T A : Op X)

/-- The largest absolute row or column sum, with value zero on the empty block. -/
def height : ℝ :=
  max ‖fun i => ∑ j, ‖columns T i j‖‖ ‖fun j => ∑ i, ‖columns T i j‖‖

theorem height_le {b : ℝ} (hb : 0 ≤ b) : height T ≤ b ↔ Good T b := by
  simp only [height,max_le_iff,pi_norm_le_iff_of_nonneg hb,
    Real.norm_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)),Good,Bound]

/-- We use a common envelope for both charts. The zeroth power of the
ambient operator is the identity even outside the finite window. -/
def envelope (k : ℕ) : ℝ :=
  if k = 0 then 1 else max (height (T^k)) (height (A^k))

theorem zero : envelope T A 0 = 1 := if_pos rfl

theorem nonneg (k : ℕ) : 0 ≤ envelope T A k := by
  unfold envelope
  split
  · exact zero_le_one
  exact le_max_of_le_left (le_max_of_le_left (norm_nonneg _))

theorem least {k : ℕ} (hk : 0 < k) {b : ℝ} (hb : 0 ≤ b) :
    envelope T A k ≤ b ↔ Good (T^k) b ∧ Good (A^k) b := by
  rw [envelope,if_neg hk.ne',max_le_iff,height_le _ hb,height_le _ hb]

theorem controls {k : ℕ} (hk : 0 < k) :
    Good (T^k) (envelope T A k) ∧ Good (A^k) (envelope T A k) :=
  (least T A hk (nonneg T A k)).mp le_rfl

theorem one {b : ℝ} (hb : 0 ≤ b) (good : Good T b ∧ Good A b) :
    envelope T A 1 ≤ b := by
  apply (least T A Nat.one_pos hb).mpr
  simpa only [pow_one] using good

#print axioms height_le
#print axioms zero
#print axioms nonneg
#print axioms least
#print axioms controls
#print axioms one
end OrbitSeq.Stages
