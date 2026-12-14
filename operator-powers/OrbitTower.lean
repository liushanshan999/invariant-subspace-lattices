import OrbitFund
import OrbitScheduleLabels
import OrbitGaugePrepay
import OrbitRepair

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Tower
open OrbitClosed OrbitRows OrbitRows.Splice OrbitRows.Splice.Geo Carry Module

/-- The memory of the recursion contains only the current finite layer.
In particular no future projection bound occurs in the current debit. -/
structure State (P : Type) [SemilatticeSup P] [OrderBot P] {ε : ℝ}
    (h : Fund.Rates ε) (n : ℕ) where
  J : Type
  [fj : Fintype J]
  [dj : DecidableEq J]
  [nj : Nonempty J]
  l : Schedule.Labels P J
  X : Type
  [fx : Fintype X]
  [dx : DecidableEq X]
  [nx : Nonempty X]
  d : ℕ
  hd : 1 < d
  b : Basis (J × Fin d) ℂ (X → ℂ)
  T : Op X
  ht : Build.Extends b T
  G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)
  good : Good T (h.r n)
  aux : Good (G.conj T) (h.r n)
  table : Menu b
  A : ℝ
  R : ℝ
  hA : 0 ≤ A
  hR : 0 ≤ R
  C : ℝ
  chart : Chart G C
  D : ℝ
  hD : 0 ≤ D
  test : ∀ i ∈ Finset.univ.map l.label, Good (pick l.label b i) D
  cap : ℝ
  ok : 0 < cap
  paid : cap ≤ 1 / (1 + Fintype.card J * D)

attribute [instance] State.fj State.dj State.nj State.fx State.dx State.nx

variable {P : Type} [SemilatticeSup P] [OrderBot P] {ε : ℝ} {h : Fund.Rates ε}
    {n : ℕ} (s : State P h n)

theorem weight (n : ℕ) : (Round.a n : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Round.bounds n).1.ne'

theorem weight_le (n : ℕ) : ‖(Round.a n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Round.bounds n).1]
  exact (Round.bounds n).2

theorem State.cost : 0 < Round.cost n s.cap := (Round.cost_bounds n s.ok).1

theorem State.prepaid :
    Nonempty (Prepay s.table s.G (weight n) n s.C s.A s.R (Round.cost n s.cap)) :=
  prepay s.table s.G (weight n) n s.C s.A s.R s.cost

theorem State.signal : 0 < 1+2*Fintype.card s.X*s.C := by
  have hc := zero_le_one.trans s.chart.one
  positivity

theorem enlarge {X Y Z : Type} [Nonempty X] (e : ((X ⊕ X) ⊕ Z) ≃ Y) : Nonempty Y :=
  ⟨e (.inl (.inl (Classical.arbitrary X)))⟩

#print axioms weight
#print axioms weight_le
#print axioms State.cost
#print axioms State.prepaid
#print axioms State.signal
#print axioms enlarge
end OrbitSeq.Tower
