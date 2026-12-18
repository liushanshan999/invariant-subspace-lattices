import OrbitOrdinaryEdge

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Tower
open OrbitClosed OrbitRows OrbitRows.Splice OrbitRows.Splice.Geo Carry

/-- An ordinary stage visits its assigned affine target, adds the prescribed
label if necessary and supplies all relations on the enlarged set of labels. -/
theorem ordinary {P : Type} [SemilatticeSup P] [OrderBot P] {ε : ℝ} {h : Fund.Rates ε}
    {n : ℕ} (s : State P h n) (k : ℕ) (hk : n = Round.ordinary k)
    (p : Schedule.Positive P) :
    ∃ t : State P h (n+1), Nonempty (Edge s t) ∧ p.val ∈ Set.range t.l.label := by
  let l := s.l.add p
  obtain ⟨m,q,rules⟩ := make_rules (Set.range (marks l.label))
  obtain ⟨p₀⟩ := s.prepaid
  obtain ⟨x⟩ := Ordinary.build s k q p₀
  obtain ⟨y⟩ := Ordinary.pay x l
  refine ⟨y.state,y.edge hk (s.l.old p) rules,?_⟩
  change p.val ∈ Set.range (s.l.add p).label
  rw [s.l.range_add p]
  exact Set.mem_insert _ _

#print axioms ordinary
end OrbitSeq.Tower
