import OrbitRefPowerGeoScale
import OrbitGeoStar

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Finset
variable {J X : Type} [DecidableEq J] [DecidableEq X] {d H l m : ℕ}
  (b : Basis (J × Fin d) ℂ (X → ℂ)) (len : H+l = d)
  (q : Fin m → Rule J) (s t η : ℂ)

def putCell (X : Type) [DecidableEq X] (a : J) (r : Fin m) :
    (Fin l → ℂ) →ₗ[ℂ] (X ⊕ Slots J m l → ℂ) :=
  (Pi.basisFun ℂ _).constr ℂ (cell X a r)

def participantSpan (r : Fin m) :=
  Submodule.span ℂ {x | ∃ a ∈ insert (q r).root (q r).others, ∃ i : Fin l,
    star b len q s t η a r i = x}

/-- The exact residual of one relation is supported in its root slot.
This is an identity of vectors, not an estimate on each basis vector. -/
theorem participant (hs : s ≠ 0) (ht : t ≠ 0) (r : Fin m) (x : X → ℂ)
    (hx : x ∈ tail b (q r).src H) :
    includeOld X (Slots J m l) x +
      η • putCell X (q r).root r (tailRead b len s t (q r).src x) ∈
      participantSpan b len q s t η r := by
  let W := participantSpan b len q s t η r
  let P := (includeOld X (Slots J m l)).comp (intoTail b len s t (q r).src) +
    η • (putCell X (q r).root r : (Fin l → ℂ) →ₗ[ℂ] _)
  have le : LinearMap.range P ≤ W := by
    rw [← Submodule.map_top,← (Pi.basisFun ℂ (Fin l)).span_eq]
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change P (Pi.basisFun ℂ _ i) ∈ W
    simp only [P,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,intoTail,
      putCell,Basis.constr_basis]
    rw [← offset b len q s t η r i]
    exact W.add_mem (Submodule.subset_span ⟨_,mem_insert_self _ _,i,rfl⟩)
      (W.sum_mem fun a ha => Submodule.subset_span ⟨a,mem_insert_of_mem ha,i,rfl⟩)
  apply le
  refine ⟨tailRead b len s t (q r).src x,?_⟩
  simp only [P,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    into_from b len s t hs ht _ x hx]

variable [Fintype J] [Fintype X]

/-- The same final scalar works for all rules, independently of their
source maps. The norm is taken after inserting the physical residual. -/
theorem residual (hs : s ≠ 0) (ht : t ≠ 0)
    {U : Type} [Fintype U] [DecidableEq U]
    (P : Fin m → (U → ℂ) →ₗ[ℂ] (X → ℂ)) {δ : ℝ} (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < δ ∧
    ∃ E : Fin m → (U → ℂ) →ₗ[ℂ] (X ⊕ Slots J m l → ℂ),
    ∀ r, Bound (fun u => E r (unitCol u)) δ ∧
      ∀ v, P r v ∈ tail b (q r).src H →
      includeOld X _ (P r v) + E r v ∈ participantSpan b len q s t η r := by
  let F := fun r : Fin m => (putCell X (q r).root r).comp
    ((tailRead b len s t (q r).src).comp (P r))
  obtain ⟨w,hw,lt,h⟩ := common_scale F hd
  exact ⟨w,hw,lt,fun r => (w:ℂ) • F r,fun r => ⟨h r,fun v hv =>
    participant b len q s t w hs ht r (P r v) hv⟩⟩

#print axioms participant
#print axioms residual
end OrbitRows.Splice.Geo
