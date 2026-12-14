import OrbitTowerPath
import OrbitTowerWrite
import OrbitOrdinary

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Tower
variable {P : Type} [SemilatticeSup P] [OrderBot P] {ε : ℝ}

theorem succession (h : Fund.Rates ε) (f : ℕ → Schedule.Positive P) : Succession h f := by
  intro n s
  by_cases hn : n ∈ Set.range Round.ordinary
  · obtain ⟨k,hk⟩ := hn
    obtain ⟨t,edge,seen⟩ := ordinary s k hk.symm (f k)
    refine ⟨t,edge,?_⟩
    intro i hi
    rw [Round.ordinary_strict.injective (hi.symm.trans hk.symm)]
    exact seen
  obtain ⟨t,edge⟩ := writing s hn
  exact ⟨t,edge,fun i hi => (hn ⟨i,hi.symm⟩).elim⟩

/-- No boundedness hypothesis on the sequence of oblique projections
or prescribed family of finite operators is needed. -/
theorem build (P : Type) [SemilatticeSup P] [OrderBot P] [Countable P] [Nontrivial P]
    (h : Fund.Rates ε) : Nonempty (Path P h) := by
  obtain ⟨f,hf⟩ := Schedule.enumerate P
  exact path hf (succession h f)

#print axioms succession
#print axioms build
#check @build
end OrbitSeq.Tower
