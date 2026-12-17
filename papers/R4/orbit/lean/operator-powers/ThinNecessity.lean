import ThinChain
import ThinCode
import ThinSplit

set_option autoImplicit false
noncomputable section
namespace Thin
open Set TopologicalSpace CompleteLattice ThinCode

def Wide (L : Type) [PartialOrder L] : Prop :=
  ∃ g : (ℕ → Bool) → L, ∀ i j, i ≠ j → ¬ g i ≤ g j

theorem hull_cantor {E L : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SecondCountableTopology E] [CompleteSpace E] (F : L → Submodule ℂ E)
    (R : Hull F → Hull F → Prop) (ho : IsOpen {p : Hull F × Hull F | R p.1 p.2})
    (hs : ∀ x y, R x y → R y x) (hir : ∀ x, ¬ R x x)
    (S : Set (Hull F)) (hu : ¬ S.Countable)
    (hc : ∀ A : Set (Hull F), A ⊆ S → (∀ x ∈ A, ∀ y ∈ A, ¬ R x y) → A.Countable) :
    ∃ f : (ℕ → Bool) → Hull F, ∀ i j, i ≠ j → R (f i) (f j) := by
  letI : (uniformity Bool).IsCountablyGenerated := by
    rw [DiscreteUniformity.eq_principal_idRel]
    infer_instance
  letI : (uniformity (Code E)).IsCountablyGenerated := by infer_instance
  letI : MetricSpace (Code E) := UniformSpace.metricSpace (Code E)
  letI : CompleteSpace (Hull F) := isClosed_closure.completeSpace_coe
  exact ThinSplit.cantor R ho hs hir S hu hc

theorem dichotomy (L E : Type) [CompleteLattice L] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [SecondCountableTopology E] [CompleteSpace E]
    (T : E →L[ℂ] E) (F : L → Submodule ℂ E)
    (hF : ∀ a b, F a ≤ F b ↔ a ≤ b)
    (hc : ∀ U : Submodule ℂ E,
      (IsClosed (U : Set E) ∧ MapsTo T (U : Set E) U) ↔ ∃ a, U = F a) :
    Countable {a : L // IsCompactElement a} ∨ Wide L := by
  classical
  have valid (a : L) := (hc (F a)).mpr ⟨a,rfl⟩
  let R (z w : Hull F) := sep z.val w.val ∧ sep w.val z.val
  have hsep (a b : L) : sep (point F a).val (point F b).val ↔ ¬ a ≤ b :=
    (sep_iff (F a) (F b) (valid b).1).trans (not_congr (hF _ _))
  have inj : Function.Injective (point F) := by
    intro a b e
    apply le_antisymm
    · by_contra h
      have s := (hsep a b).mpr h
      rw [e] at s
      exact (hsep b b).mp s le_rfl
    · by_contra h
      have s := (hsep b a).mpr h
      rw [e] at s
      exact (hsep b b).mp s le_rfl
  let K := {a : L | IsCompactElement a}
  let S := point F '' K
  by_cases hct : S.Countable
  · exact Or.inl ((hct.preimage inj).mono (show K ⊆ point F ⁻¹' S from
      fun a ha => ⟨a,ha,rfl⟩)).to_subtype
  have independent (A : Set (Hull F)) (hsub : A ⊆ S)
      (hind : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y) : A.Countable := by
    let C := {a ∈ K | point F a ∈ A}
    have count := chain_countable L E T F hF hc C (fun _ h => h.1) (by
      intro a ha b hb
      by_contra! h
      exact hind _ ha.2 _ hb.2 ⟨(hsep _ _).mpr h.1, (hsep _ _).mpr h.2⟩)
    apply (count.image (point F)).mono
    intro z hz
    obtain ⟨a,ha,rfl⟩ := hsub hz
    exact ⟨a,⟨ha,hz⟩,rfl⟩
  have ho : IsOpen {p : Hull F × Hull F | R p.1 p.2} := by
    have hf : Continuous (fun p : Hull F × Hull F => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hg : Continuous (fun p : Hull F × Hull F => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact (sep_open _ _ hf hg).inter (sep_open _ _ hg hf)
  have hir : ∀ z, ¬ R z z := fun z h => separated F z z h.1 le_rfl
  obtain ⟨f,hf⟩ := hull_cantor F R ho (fun _ _ h => h.symm) hir S hct independent
  choose g hg using fun i => (hc _).mp
    (invariant F T (fun a => (valid a).2) (f i))
  refine Or.inr ⟨g, fun i j hij le => separated F _ _ (hf i j hij).1 ?_⟩
  rw [hg i, hg j]
  exact (hF _ _).mpr le

#print axioms hull_cantor
#print axioms dichotomy
end Thin
