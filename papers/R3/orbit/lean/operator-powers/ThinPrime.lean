import ThinTheorem
import Mathlib.Order.UpperLower.Principal

set_option autoImplicit false
noncomputable section
namespace Thin
open Set TopologicalSpace CompleteLattice ThinPositive

variable {L P : Type} [CompleteLattice L] [PartialOrder P]

/-- For every generator, a largest element not dominating it exists.
This forces countability even when there are large antichains. -/
theorem countable_splits (h : Attainable L) (u v : P → L)
    (hu : ∀ i j, u i ≤ u j ↔ i ≤ j)
    (hv : ∀ i x, x ≤ v i ↔ ¬ u i ≤ x) : Countable P := by
  classical
  obtain ⟨E,_,_,_,_,T,F,hF,hc⟩ := h
  letI : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have witness (i : P) : ∃ U : countableBasis E,
      (∃ x ∈ F (u i), x ∈ U.val) ∧ U.val ⊆ (F (v i) : Set E)ᶜ := by
    have hn : ¬ (F (u i) : Set E) ⊆ F (v i) :=
      fun he => (hv i _).mp ((hF _ _).mp he) le_rfl
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hn
    have hcl := ((hc (F (v i))).mpr ⟨v i,rfl⟩).1
    obtain ⟨U,hU,hxu,hsub⟩ := (isBasis_countableBasis E).mem_nhds_iff.mp
      (hcl.isOpen_compl.mem_nhds hx')
    exact ⟨⟨U,hU⟩,⟨x,hx,hxu⟩,hsub⟩
  choose W hW using witness
  have step (i j : P) (eq : W i = W j) : i ≤ j := by
    by_contra h
    obtain ⟨x,hx,hxw⟩ := (hW j).1
    rw [← eq] at hxw
    have le := (hv i (u j)).mpr (fun hi => h ((hu i j).mp hi))
    exact (hW i).2 hxw ((hF _ _).mpr le hx)
  exact (show Function.Injective W from fun i j e =>
    le_antisymm (step i j e) (step j i e.symm)).countable

/-- No distributivity or antichain hypothesis: a countable family of compact
generators suffices, since every compact is a finite join of generators. -/
theorem generated_by {ι : Type} [Countable ι] [Nontrivial L] (u : ι → L)
    (hu : ∀ i, IsCompactElement (u i))
    (hg : ∀ x, sSup {y | ∃ i, u i ≤ x ∧ u i = y} = x) : Universal L := by
  classical
  have hgen : IsCompactlyGenerated L := by
    constructor
    intro x
    exact ⟨_,by rintro _ ⟨i,_,rfl⟩; exact hu i,hg x⟩
  have hc : Countable {x : L // IsCompactElement x} := by
    let f (t : Finset ι) := t.sup u
    have sub : {x : L | IsCompactElement x} ⊆ range f := by
      intro x hx
      let j := {i : ι // u i ≤ x}
      have he : x ≤ ⨆ i : j, u i.val := by
        refine (hg x).ge.trans (sSup_le ?_)
        rintro _ ⟨i,hi,rfl⟩
        exact le_iSup (fun i : j => u i.val) ⟨i,hi⟩
      obtain ⟨t,ht⟩ := (isCompactElement_iff x).mp hx j (fun i => u i.val) he
      refine ⟨t.image Subtype.val,?_⟩
      unfold f
      rw [Finset.sup_image]
      exact le_antisymm (Finset.sup_le fun i _ => i.property) ht
    exact ((countable_range f).mono sub).to_subtype
  exact simultaneous L hc

theorem lower_necessary (h : Attainable (LowerSet P)) : Countable P := by
  refine countable_splits h LowerSet.Iic (fun i => (UpperSet.Ici i).compl) ?_ ?_
  · intro i j
    exact LowerSet.Iic_le.trans LowerSet.mem_Iic_iff
  intro i s
  rw [LowerSet.Iic_le]
  constructor
  · exact fun hle hi => (show ¬ i ≤ i from hle hi) le_rfl
  · intro hn y hy
    exact fun hiy => hn (s.lower hiy hy)

theorem lower_sufficient (P : Type) [PartialOrder P] [Nonempty P] [Countable P] :
    Universal (LowerSet P) := by
  letI : Nontrivial (LowerSet P) :=
    ⟨⟨LowerSet.Iic (Classical.arbitrary P),⊥,LowerSet.Iic_ne_bot⟩⟩
  apply generated_by LowerSet.Iic
  · intro i
    rw [isCompactElement_iff_le_of_directed_sSup_le]
    intro s _ _ hs
    obtain ⟨a,ha,hi⟩ := LowerSet.mem_sSup_iff.mp (LowerSet.Iic_le.mp hs)
    exact ⟨a,ha,LowerSet.Iic_le.mpr hi⟩
  · intro x
    apply le_antisymm
    · exact sSup_le (by rintro _ ⟨i,hi,rfl⟩; exact hi)
    intro i hi
    exact LowerSet.mem_sSup_iff.mpr
      ⟨LowerSet.Iic i,⟨i,LowerSet.Iic_le.mpr hi,rfl⟩,LowerSet.mem_Iic_iff.mpr le_rfl⟩

theorem lower_classification (P : Type) [PartialOrder P] [Nonempty P] :
    (Attainable (LowerSet P) ↔ Countable P) ∧
      (Attainable (LowerSet P) ↔ Universal (LowerSet P)) := by
  have f (h : Countable P) := @lower_sufficient P _ _ h
  exact ⟨⟨lower_necessary, fun h => attainable_of_universal (f h)⟩,
    ⟨fun h => f (lower_necessary h), attainable_of_universal⟩⟩

#print axioms countable_splits
#print axioms generated_by
#print axioms lower_necessary
#print axioms lower_sufficient
#print axioms lower_classification
end Thin
