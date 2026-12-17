import OrbitTowerEdge
import OrbitRound

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Tower
open OrbitClosed OrbitRows OrbitRows.Splice OrbitRows.Splice.Geo Carry
variable {P : Type} [SemilatticeSup P] [OrderBot P] {ε : ℝ} {h : Fund.Rates ε}

theorem empty_marks {n : ℕ} (s : State P h n) :
    ∅ ∈ Set.range (marks s.l.label) := by
  classical
  let I : Idl P := ⟨fun i => decide (i = ⊥),by
    refine ⟨by simp,?_,?_⟩
    · intro i j hij hj
      exact decide_eq_true (le_bot_iff.mp (hij.trans_eq (of_decide_eq_true hj)))
    intro i j hi hj
    simp [of_decide_eq_true hi,of_decide_eq_true hj]⟩
  refine ⟨I,Finset.eq_empty_of_forall_notMem ?_⟩
  intro j hj
  exact s.l.nonzero j (of_decide_eq_true ((mark_iff _ _ _).mp hj))

def Initial (s : State P h 0) : Prop :=
  Good s.T (1/8) ∧ Good (s.G.conj s.T) (1/8)

theorem start (h : Fund.Rates ε) (p : Schedule.Positive P) :
    ∃ s : State P h 0, Initial s := by
  let l := Schedule.Labels.first p
  obtain ⟨_,ht,_,_,g,g'⟩ := Round.initial (d := 5) le_rfl
  obtain ⟨C,hC⟩ := chart_exists (Round.chart 5)
  obtain ⟨D,hD,test⟩ := Fund.pick_bound l.label (Round.first 5)
  have nn := mul_nonneg (Nat.cast_nonneg (Fintype.card Unit) (α := ℝ)) hD
  obtain ⟨ok,_,paid⟩ := Fund.next_bounds one_pos nn
  have le : 1/8 ≤ h.r 0 := by linarith only [h.lower 0,h.pos]
  let s : State P h 0 :=
    { J := Unit, l := l, X := Round.Seed 5, d := 5, hd := by decide
      b := Round.first 5, T := Round.start 5, ht := ht, G := Round.chart 5
      good := Bound.mono g le, aux := Bound.mono g' le
      table := Menu.first (Round.first 5), A := 0, R := 0, hA := le_rfl, hR := le_rfl
      C := C, chart := hC, D := D, hD := hD, test := test
      cap := Fund.next 1 (Fintype.card Unit * D), ok := ok, paid := paid }
  exact ⟨s,g,g'⟩

#print axioms empty_marks
#print axioms start
end OrbitSeq.Tower
