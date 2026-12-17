import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Topology.Bases

set_option autoImplicit false
noncomputable section
namespace Thin
open Set TopologicalSpace CompleteLattice

/-- Every element of a compact-element chain has a basic open set meeting
its image but missing the images of all smaller members of that chain. -/
theorem chain_countable (L E : Type) [CompleteLattice L] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [SecondCountableTopology E] (T : E →L[ℂ] E)
    (F : L → Submodule ℂ E) (hF : ∀ a b, F a ≤ F b ↔ a ≤ b)
    (hc : ∀ U : Submodule ℂ E,
      (IsClosed (U : Set E) ∧ Set.MapsTo T (U : Set E) U) ↔ ∃ a, U = F a)
    (C : Set L) (hk : ∀ a ∈ C, IsCompactElement a)
    (hchain : ∀ a ∈ C, ∀ b ∈ C, a ≤ b ∨ b ≤ a) : C.Countable := by
  classical
  have witness (a : C) : ∃ U : countableBasis E,
      (∃ x ∈ F a.val, x ∈ U.val) ∧
      ∀ b ∈ C, b < a.val → ∀ x ∈ F b, x ∉ U.val := by
    let S := {b ∈ C | b < a.val}
    by_cases hne : S.Nonempty
    · have hd : DirectedOn (· ≤ ·) S := by
        intro b hb c hc'
        rcases hchain b hb.1 c hc'.1 with h | h
        · exact ⟨c, hc', h, le_rfl⟩
        · exact ⟨b, hb, le_rfl, h⟩
      have hl : sSup S < a.val :=
        (hk _ a.property).directed_sSup_lt_of_lt hne hd (fun _ hb => hb.2)
      have hnot : ¬ (F a.val : Set E) ⊆ (F (sSup S) : Set E) :=
        fun h => hl.not_ge ((hF _ _).mp h)
      obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hnot
      have hclosed := ((hc (F (sSup S))).mpr ⟨_,rfl⟩).1
      obtain ⟨U,hU,hxu,hsub⟩ := (isBasis_countableBasis E).mem_nhds_iff.mp
        (hclosed.isOpen_compl.mem_nhds hx')
      refine ⟨⟨U,hU⟩,⟨x,hx,hxu⟩,?_⟩
      intro b hb hlt y hy hyU
      exact hsub hyU ((hF b (sSup S)).mpr (le_sSup (show b ∈ S from ⟨hb,hlt⟩)) hy)
    · obtain ⟨U,hU,hzu,_⟩ := (isBasis_countableBasis E).mem_nhds_iff.mp
        (isOpen_univ.mem_nhds (Set.mem_univ (0 : E)))
      exact ⟨⟨U,hU⟩,⟨0, (F a.val).zero_mem, hzu⟩,
        fun b hb hlt => (hne ⟨b,hb,hlt⟩).elim⟩
  choose U hU using witness
  have distinct (a b : C) (hab : a.val < b.val) : U a ≠ U b := by
    intro eq
    obtain ⟨x,hx,hxu⟩ := (hU a).1
    rw [eq] at hxu
    exact (hU b).2 a.val a.property hab x hx hxu
  have hi : Function.Injective U := by
    intro a b eq
    apply Subtype.ext
    by_contra ne
    rcases hchain a.val a.property b.val b.property with hab | hba
    · exact distinct a b (lt_of_le_of_ne hab ne) eq
    · exact distinct b a (lt_of_le_of_ne hba (Ne.symm ne)) eq.symm
  exact hi.countable

#print axioms chain_countable
end Thin
