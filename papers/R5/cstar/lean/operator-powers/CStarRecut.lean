import CStarPath
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace Recut
open Filter Set Topology
variable {A B : Type*} [NormedRing A] [NormedRing B] [NormedAlgebra ℂ A] [NormedAlgebra ℂ B]
  [CompleteSpace A] [CompleteSpace B]

/-- A path from the current image to the prescribed target. -/
structure Stage (π : A → B) (b : B) where
  x : A
  q : ℝ → B
  start : q 0 = π x
  finish : q 1 = b
  cx : spectralRadius ℂ x = 0
  cq : ContinuousOn q (Icc 0 1)
  rq : ∀ t ∈ Icc (0 : ℝ) 1, spectralRadius ℂ (q t) = 0

variable {π : A → B} {b : B}

def Stage.close (u : Stage π b) (δ : ℝ) := ∀ t ∈ Icc (0 : ℝ) 1, dist (u.q t) b ≤ δ

def Stage.bound (u : Stage π b) (v : ℕ × ℝ) :=
  0 < v.1 ∧ ‖u.x ^ v.1‖ < v.2 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖u.q t ^ v.1‖ < v.2

def scale (n : ℕ) := (1/2 : ℝ)^n

theorem witness (u : Stage π b) (n : ℕ) :
    ∃ d : ℕ, u.bound (d, scale n ^ d) := by
  have pos : 0 < scale n := by unfold scale; positivity
  obtain ⟨i,hi,hx⟩ := CStarPath.small_power u.x u.cx (half_pos pos)
  obtain ⟨j,hj,hq⟩ := CStarPath.uniform_power isCompact_Icc u.cq u.rq (half_pos pos)
  have lt := pow_lt_pow_left₀ (half_lt_self pos) (half_pos pos).le (Nat.mul_pos hi hj).ne'
  refine ⟨i*j, Nat.mul_pos hi hj, ?_, fun t ht => ?_⟩
  · apply lt_of_le_of_lt _ lt
    rw [pow_mul, pow_mul]
    exact (norm_pow_le' _ hj).trans (pow_le_pow_left₀ (norm_nonneg _) hx.le j)
  · apply lt_of_le_of_lt _ lt
    rw [Nat.mul_comm i j, pow_mul, pow_mul]
    exact (norm_pow_le' _ hi).trans (pow_le_pow_left₀ (norm_nonneg _) (hq t ht) i)

/-- Only finitely many strict estimates must survive a step. There is
no exact endpoint or common nilpotency order in this hypothesis. -/
def Advance (π : A → B) (b : B) : Prop :=
  ∀ (u : Stage π b) (δ : ℝ), u.close δ → ∀ ε : ℝ, 0 < ε →
    ∀ F : Finset (ℕ × ℝ), (∀ v ∈ F, u.bound v) →
    ∃ w : Stage π b, w.close ε ∧ dist w.x u.x ≤ 2 * δ + ε ∧ ∀ v ∈ F, w.bound v

structure State (π : A → B) (b : B) where
  u : Stage π b
  list : Finset (ℕ × ℝ)
  valid : ∀ v ∈ list, u.bound v

theorem step (adv : Advance π b) (s : State π b) (n : ℕ) (δ ε : ℝ)
    (hs : s.u.close δ) (he : 0 < ε) :
    ∃ w : State π b, w.u.close ε ∧ dist w.u.x s.u.x ≤ 2*δ+ε ∧
      s.list ⊆ w.list ∧ ∃ d : ℕ, 0 < d ∧ (d, scale n ^ d) ∈ w.list := by
  classical
  obtain ⟨d, hd⟩ := witness s.u n
  let F := insert (d, scale n ^ d) s.list
  have ok : ∀ v ∈ F, s.u.bound v := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | h
    · exact hd
    exact s.valid v h
  obtain ⟨w,hw,hdist,hb⟩ := adv s.u δ hs ε he F ok
  exact ⟨⟨w,F,hb⟩,hw,hdist,Finset.subset_insert _ _,d,hd.1,Finset.mem_insert_self _ _⟩

#print axioms witness
#print axioms step
end Recut
