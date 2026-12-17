import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Bases

set_option autoImplicit false
noncomputable section
namespace ThinCode
open Set TopologicalSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [SecondCountableTopology E]
variable {L : Type}

abbrev Code (E : Type) [NormedAddCommGroup E] [SecondCountableTopology E] :=
  (countableBasis E → E) × (countableBasis E → Bool)

def sample (M : Submodule ℂ E) (U : countableBasis E) : M := by
  classical
  exact if h : ∃ x : M, x.val ∈ U.val then h.choose else 0

/-- Keep one witness for each basic open set met, and one bit for each miss. -/
def encode (M : Submodule ℂ E) : Code E := by
  classical
  exact (fun U => (sample M U).val, fun U => decide (∀ x ∈ M, x ∉ U.val))

def sep (z w : Code E) : Prop :=
  ∃ U : countableBasis E, z.1 U ∈ U.val ∧ w.2 U = true

theorem miss (M : Submodule ℂ E) (U : countableBasis E) :
    (encode M).2 U = true ↔ ∀ x ∈ M, x ∉ U.val := by
  classical
  exact decide_eq_true_iff

theorem sep_iff (M N : Submodule ℂ E) (hN : IsClosed (N : Set E)) :
    sep (encode M) (encode N) ↔ ¬ M ≤ N := by
  constructor
  · rintro ⟨U,hx,hU⟩ h
    exact (miss N U).mp hU _ (h (sample M U).property) hx
  · intro h
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬ (M : Set E) ⊆ N from h)
    obtain ⟨U,hU,hxu,hin⟩ := (isBasis_countableBasis E).mem_nhds_iff.mp
      (hN.isOpen_compl.mem_nhds hx')
    let V : countableBasis E := ⟨U,hU⟩
    have hit : ∃ y : M, y.val ∈ V.val := ⟨⟨x,hx⟩,hxu⟩
    refine ⟨V,?_,(miss N V).mpr (fun _ hy hu => hin hu hy)⟩
    change (sample M V).val ∈ V.val
    rw [sample, dif_pos hit]
    exact hit.choose_spec

omit [NormedSpace ℂ E] in
theorem sep_open {X : Type} [TopologicalSpace X] (f g : X → Code E)
    (hf : Continuous f) (hg : Continuous g) : IsOpen {x | sep (f x) (g x)} := by
  simp only [sep, setOf_exists, setOf_and]
  refine isOpen_iUnion fun U => IsOpen.inter ?_ ?_
  · exact (isOpen_of_mem_countableBasis U.property).preimage
      ((continuous_apply U).comp hf.fst)
  · exact (isOpen_discrete {true}).preimage ((continuous_apply U).comp hg.snd)

variable (F : L → Submodule ℂ E)

abbrev Hull := ↥(closure (range (fun a => encode (F a))))

def point (a : L) : Hull F := ⟨encode (F a), subset_closure ⟨a,rfl⟩⟩

/-- Values of continuous sections respecting the original subspaces.
No convergence of the subspaces in a hyperspace is required. -/
def values (z : Code E) : Submodule ℂ E where
  carrier := {x | ∃ f : Code E → E, Continuous f ∧ (∀ a, f (encode (F a)) ∈ F a) ∧ f z = x}
  zero_mem' := ⟨fun _ => 0, continuous_const, fun a => (F a).zero_mem, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,hfa,rfl⟩ ⟨g,hg,hga,rfl⟩
    exact ⟨fun w => f w + g w, hf.add hg, fun a => (F a).add_mem (hfa a) (hga a), rfl⟩
  smul_mem' := by
    rintro c _ ⟨f,hf,hfa,rfl⟩
    exact ⟨fun w => c • f w, hf.const_smul c, fun a => (F a).smul_mem c (hfa a), rfl⟩

def decode (z : Hull F) : Submodule ℂ E := (values F z.val).topologicalClosure

theorem invariant (T : E →L[ℂ] E) (hT : ∀ a, MapsTo T (F a : Set E) (F a))
    (z : Hull F) : IsClosed (decode F z : Set E) ∧ MapsTo T (decode F z : Set E) (decode F z) := by
  have h : MapsTo T (values F z.val : Set E) (values F z.val) := by
    rintro _ ⟨f,hf,hfa,rfl⟩
    exact ⟨T ∘ f, T.continuous.comp hf, fun a => hT a (hfa a), rfl⟩
  exact ⟨(values F z.val).isClosed_topologicalClosure, h.closure T.continuous⟩

theorem avoids (z : Hull F) (U : countableBasis E) (hU : z.val.2 U = true) :
    (decode F z : Set E) ⊆ U.valᶜ := by
  have ho := isOpen_of_mem_countableBasis U.property
  apply closure_minimal _ ho.isClosed_compl
  rintro _ ⟨f,hf,hfa,rfl⟩
  let A := {w : Code E | f w ∈ U.val ∧ w.2 U = true}
  have hbit : Continuous (fun w : Code E => w.2 U) := (continuous_apply U).comp continuous_snd
  have hA : IsOpen A := (ho.preimage hf).inter ((isOpen_discrete {true}).preimage hbit)
  have sub : range (fun a => encode (F a)) ⊆ Aᶜ := by
    rintro _ ⟨a,rfl⟩ ha
    exact (miss (F a) U).mp ha.2 _ (hfa a) ha.1
  exact fun hin => closure_minimal sub hA.isClosed_compl z.property ⟨hin,hU⟩

theorem separated (z w : Hull F) (h : sep z.val w.val) : ¬ decode F z ≤ decode F w := by
  rintro le
  obtain ⟨U,hn,hU⟩ := h
  have hv : z.val.1 U ∈ values F z.val :=
    ⟨fun t => t.1 U, (continuous_apply U).comp continuous_fst,
      fun a => (sample (F a) U).property, rfl⟩
  exact avoids F w U hU (le ((values F z.val).le_topologicalClosure hv)) hn

#print axioms miss
#print axioms sep_iff
#print axioms sep_open
#print axioms invariant
#print axioms avoids
#print axioms separated
end ThinCode
