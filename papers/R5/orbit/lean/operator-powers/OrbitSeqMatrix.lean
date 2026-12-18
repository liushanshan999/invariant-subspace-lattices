import OrbitSeqLift

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open OrbitRows Finset
variable (p : Scale) {X : Type} [Fintype X] (i : X ↪ ℕ) (T : Op X)

/-- The zero extension of the finite matrix is independent of the scale. -/
def entry (r c : ℕ) : ℂ :=
  ∑ j, if r = i j then T (fun k => if i k = c then 1 else 0) j else 0

theorem entries (r c : ℕ) : coord p r (lift p i T (vec p c)) = entry i T r c := by
  have h : read p i (vec p c) = fun k => if i k = c then 1 else 0 :=
    funext fun k => coord_vec p (i k) c
  change coord p r (put p i (T (read p i (vec p c)))) = _
  rw [h,coord_put]
  rfl

theorem lift_put (v : X → ℂ) : lift p i T (put p i v) = put p i (T v) := by
  change put p i (T (read p i (put p i v))) = _
  rw [read_put]

theorem power_put (k : ℕ) (v : X → ℂ) :
    (lift p i T ^ k) (put p i v) = put p i ((T^k) v) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ',pow_succ' T,ContinuousLinearMap.mul_apply,Module.End.mul_apply,ih,lift_put]

theorem lift_power {k : ℕ} (hk : 0 < k) : lift p i T ^ k = lift p i (T^k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply ContinuousLinearMap.ext
  intro x
  rw [pow_succ,pow_succ T,ContinuousLinearMap.mul_apply]
  exact power_put p i T n (T (read p i x))

theorem power_norm [DecidableEq X] {k : ℕ} (hk : 0 < k) {b : ℝ} (hb : 0 ≤ b)
    (h : Good (T^k) b) : ‖lift p i T ^ k‖ ≤ b := by
  rw [lift_power p i T hk]
  exact lift_norm p i _ hb h

#print axioms entries
#print axioms lift_put
#print axioms power_put
#print axioms lift_power
#print axioms power_norm
end OrbitSeq
