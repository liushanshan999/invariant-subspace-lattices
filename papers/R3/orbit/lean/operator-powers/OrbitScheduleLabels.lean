import OrbitSchedule

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Schedule
open Filter

variable {P J : Type} [SemilatticeSup P] [OrderBot P]

structure Labels (P J : Type) [SemilatticeSup P] [OrderBot P] where
  label : J ↪ P
  nonzero : ∀ i, label i ≠ ⊥

abbrev Positive (P : Type) [SemilatticeSup P] [OrderBot P] := {p : P // p ≠ ⊥}

theorem enumerate (P : Type) [SemilatticeSup P] [OrderBot P] [Nontrivial P] [Countable P] :
    ∃ f : ℕ → Positive P, Function.Surjective f := by
  obtain ⟨p,hp⟩ := exists_ne (⊥ : P)
  letI : Nonempty (Positive P) := ⟨⟨p,hp⟩⟩
  exact exists_surjective_nat _

namespace Labels
variable (L : Labels P J) (p : Positive P)

def first : Labels P Unit where
  label := ⟨fun _ => p.val,fun _ _ _ => Subsingleton.elim _ _⟩
  nonzero _ := p.property

/-- A repeated label contributes no new colour and still gives the same
sum-shaped domain for an ordinary step. -/
def Extra := Subtype (fun _ : Unit => p.val ∉ Set.range L.label)

instance extra_finite : Fintype (L.Extra p) := by
  classical
  unfold Extra
  infer_instance

instance extra_eq : DecidableEq (L.Extra p) := by
  unfold Extra
  infer_instance

instance extra_sub : Subsingleton (L.Extra p) := by
  unfold Extra
  infer_instance

def add : Labels P (J ⊕ L.Extra p) where
  label := ⟨Sum.elim L.label (fun _ => p.val),by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (L.label.injective h)
    · exact (j.property ⟨i,h⟩).elim
    · exact (i.property ⟨j,h.symm⟩).elim
    exact congrArg Sum.inr (Subsingleton.elim i j)⟩
  nonzero := by
    rintro (i|i)
    · exact L.nonzero i
    exact p.property

theorem old (i : J) : (L.add p).label (.inl i) = L.label i := rfl

theorem fresh (i : L.Extra p) :
    (L.add p).label (.inr i) = p.val ∧ p.val ∉ Set.range L.label := ⟨rfl,i.property⟩

theorem range_add : Set.range (L.add p).label = insert p.val (Set.range L.label) := by
  ext x
  constructor
  · rintro ⟨(i|i),rfl⟩
    · exact Or.inr ⟨i,rfl⟩
    exact Or.inl rfl
  rintro (rfl|⟨i,rfl⟩)
  · by_cases h : p.val ∈ Set.range L.label
    · obtain ⟨i,hi⟩ := h
      exact ⟨.inl i,hi⟩
    exact ⟨.inr ⟨(),h⟩,rfl⟩
  exact ⟨.inl i,rfl⟩

theorem once : IsEmpty (L.Extra p) ↔ p.val ∈ Set.range L.label := by
  constructor
  · intro h
    by_contra hn
    exact h.false ⟨(),hn⟩
  exact fun h => ⟨fun i => i.property h⟩

end Labels

#print axioms enumerate
#print axioms Labels.old
#print axioms Labels.fresh
#print axioms Labels.range_add
#print axioms Labels.once
end OrbitSeq.Schedule
