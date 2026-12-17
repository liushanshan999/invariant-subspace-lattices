import OrbitSeqRealize
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Factorial.Basic

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Schedule
open TopologicalSpace

abbrev Targets := ↥{z : ℂ × ℂ | ‖z.1‖ + ‖z.2‖ ≤ 2}

local instance target_inhabited : Nonempty Targets := ⟨⟨(0,0),by simp⟩⟩

def target (r : ℕ) : Targets := denseSeq Targets (Nat.unpair r).1
def u (r : ℕ) : ℂ := (target r).val.1
def v (r : ℕ) : ℂ := (target r).val.2

theorem allowed (r : ℕ) : ‖u r‖+‖v r‖ ≤ 2 := (target r).property

/-- Repeating each dense point along a fibre of the pairing function
allows a target to be approximated after an arbitrary finite prefix. -/
theorem dense_tail (a b : ℂ) (hab : ‖a‖ + ‖b‖ ≤ 2) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℕ, k ≤ r ∧ ‖u r-a‖ ≤ ε ∧ ‖v r-b‖ ≤ ε := by
  obtain ⟨n,h⟩ := (denseRange_denseSeq Targets).exists_dist_lt ⟨(a,b),hab⟩ he
  let r := Nat.pair n k
  have eq : target r = denseSeq Targets n := by simp [target,r]
  rw [dist_comm,← eq] at h
  change max (dist (u r) a) (dist (v r) b) < ε at h
  rw [dist_eq_norm,dist_eq_norm] at h
  exact ⟨r,Nat.right_le_pair n k,max_le_iff.mp h.le⟩

theorem quotient {q k r c : ℕ} (hq : 0 < q) (hr : q*(k+1) ≤ r)
    (div : Nat.factorial r ∣ c) (hc : 0 < c) : ∃ n, k ≤ n ∧ c = q*n := by
  obtain ⟨j,hj⟩ := (Nat.dvd_factorial (Nat.mul_pos hq (Nat.succ_pos k)) hr).trans div
  have pos : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp [hj] at hc)
  exact ⟨(k+1)*j,(Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ pos),
    hj.trans (Nat.mul_assoc _ _ _)⟩

variable {X : ℕ → Type} [∀ m, Fintype (X m)] [∀ m, DecidableEq (X m)]
    (a : Windows X) (m c : ℕ → ℕ)

theorem recurrent (mono : StrictMono m) (div : ∀ r, Nat.factorial r ∣ c r)
    (turn : ∀ r, a.Turn (m r) (c r) (u r) (v r)) : a.Recurrent := by
  intro q hq x y hxy k ε he
  obtain ⟨r,hr,hx,hy⟩ := dense_tail x y hxy (max k (q*(k+1))) he
  obtain ⟨n,hn,eq⟩ := quotient hq (le_max_right _ _ |>.trans hr) (div r) (turn r).1
  exact ⟨m r,n,u r,v r,((le_max_left _ _).trans hr).trans (mono.id_le r),hn,hx,hy,
    eq ▸ turn r⟩

theorem recurrent_succ (mono : StrictMono m) (div : ∀ r, Nat.factorial (r+1) ∣ c r)
    (turn : ∀ r, a.Turn (m r) (c r) (u r) (v r)) : a.Recurrent :=
  recurrent a m c mono (fun r => (Nat.factorial_dvd_factorial (Nat.le_succ r)).trans
    (div r)) turn

#print axioms allowed
#print axioms dense_tail
#print axioms quotient
#print axioms recurrent
#print axioms recurrent_succ
end OrbitSeq.Schedule
