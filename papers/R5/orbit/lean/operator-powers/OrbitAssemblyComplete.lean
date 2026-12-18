import OrbitAssemblyFromDual

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Assembly
open Build OrbitInsert Module Finset
attribute [local instance] Growth.dockEq Growth.stepEq Growth.spaceEq tailEq newEq

variable {J K X : Type} {d m : ℕ} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X]
    (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X) (ht : Extends b T)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)
    (B : ℕ) (q : Fin m → Rule (J ⊕ K)) (α ω : ℂ) (M : ℕ)
    {r η ζ δ β ε : ℝ}

theorem from_realized (hδ : 0 ≤ δ)
    (h : Growth.Realized b T ht G ha B q α ω M r η ζ δ β ε) :
    Nonempty (Step b T ht G ha B q α ω M r η ζ δ β ε) := by
  obtain ⟨hd,ρ,hρ,cap,pow,R,_,c,hc,hb,hs,_,dual⟩ := h
  let I := Ico (lower J) d
  let S := JoinPrice.degrees I (lower J) c
  let P := (coeffMap (OrbitInsert.nodes (ι := J)) R c I).comp (readMap b hd)
  exact from_dual b T ht G ha B q α ω M (S := S) (P := P) hd hc hb hρ cap pow hs hδ dual

/-- A direct constructor for the finite object used by the infinite
tower, with an independently chosen degree floor for its successor. -/
theorem complete (hd : 1 < d) (hab : ‖α‖+‖ω‖ ≤ 2) (hm : 0 < M)
    (hη : 0 < η) (hr : 1+η ≤ r) (maxr : r < 3/2) (h : Good T r) (h' : Good (G.conj T) r)
    (hz : 0 < ζ) (he : 0 < δ) (hb : 0 < β) (hw : 0 < ε) :
    Nonempty (Step b T ht G ha B q α ω M r η ζ δ β ε) :=
  from_realized b T ht G ha B q α ω M he.le
    (Growth.complete b T ht G ha B q α ω M hd hab hm hη hr maxr h h' hz he hb hw)

#print axioms from_realized
#print axioms complete
end OrbitRows.Splice.Geo.Assembly
