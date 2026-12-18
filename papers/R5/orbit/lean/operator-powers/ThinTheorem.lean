import ThinNecessity
import ThinPositive

set_option autoImplicit false
noncomputable section
namespace Thin
open Set TopologicalSpace CompleteLattice ThinPositive OrbitSeq

/-- A single operator, and every closed invariant linear subspace. -/
def Attainable (L : Type) [PartialOrder L] : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E)
      (_ : CompleteSpace E) (_ : SeparableSpace E)
      (T : E →L[ℂ] E) (F : L → Submodule ℂ E),
    (∀ a b, F a ≤ F b ↔ a ≤ b) ∧
    ∀ U : Submodule ℂ E, (IsClosed (U : Set E) ∧ MapsTo T (U : Set E) U) ↔ ∃ a, U = F a

variable {L : Type} [CompleteLattice L]

theorem necessary (h : Attainable L) (hn : ¬ Wide L) :
    Countable {x : L // IsCompactElement x} := by
  obtain ⟨E,_,_,_,_,T,F,hF,hc⟩ := h
  letI : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  exact (dichotomy L E T F hF hc).resolve_right hn

/-- The top label has a dense orbit, which directly proves separability. -/
theorem attainable_of_universal (h : Universal L) : Attainable L := by
  obtain ⟨_,_,T,F,_,_,_,_,order,_,allPowers,onto,_⟩ := h 1 zero_lt_one
  let p := supScale
  have hc : ∀ U : Submodule ℂ (Space p),
      (IsClosed (U : Set (Space p)) ∧ MapsTo (T p) (U : Set (Space p)) U) ↔
        ∃ a, U = F p a := by simpa only [pow_one] using allPowers p 1 Nat.one_pos
  have ht : (⊤ : Submodule ℂ (Space p)) = F p ⊤ := by
    obtain ⟨a,ha⟩ := (hc ⊤).mp ⟨isClosed_univ,fun _ _ => Submodule.mem_top⟩
    exact le_antisymm (ha.le.trans ((order p a ⊤).mpr le_top)) le_top
  obtain ⟨x,hx⟩ := onto p ⊤
  have dense : DenseRange (fun n : ℕ => (T p ^ n) x) := by
    have he := hx 1 Nat.one_pos
    rw [pow_one, ← ht] at he
    intro y
    rw [he]
    exact Submodule.mem_top
  exact ⟨Space p,inferInstance,inferInstance,inferInstance,dense.separableSpace',
    T p,F p,order p,hc⟩

theorem classification (L : Type) [CompleteLattice L] [Nontrivial L] [IsCompactlyGenerated L]
    (hn : ¬ Wide L) :
    (Attainable L ↔ Countable {x : L // IsCompactElement x}) ∧
    (Attainable L ↔ Universal L) := by
  have f := fun h : Attainable L => necessary h hn
  exact ⟨⟨f, fun hc => attainable_of_universal (simultaneous L hc)⟩,
    ⟨fun h => simultaneous L (f h), attainable_of_universal⟩⟩

#print axioms necessary
#print axioms attainable_of_universal
#print axioms classification
#check @classification
end Thin
