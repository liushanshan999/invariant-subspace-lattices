import OrbitRepairGrowthFix
import OrbitAssemblyRun
import OrbitGaugeMenu

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Assembly
open OrbitSeq Build OrbitInsert Module Finset

attribute [local instance] Growth.dockEq Growth.stepEq Growth.spaceEq tailEq newEq

variable {J K X : Type} {d m : ℕ}
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X]
    (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X) (ht : Extends b T)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)
    (B : ℕ) (q : Fin m → Rule (J ⊕ K)) (α ω : ℂ) (M : ℕ)
    {r η ζ δ β ε : ℝ}

/-- A transported finite target list can be carried across an ordinary
enlargement. The new list also contains every new basis vector. -/
theorem Step.menu_next
    (t : Step b T ht G ha B q α ω M r η ζ δ β ε)
    (table : Carry.Menu b) :
    ∃ next : Carry.Menu t.w, ∀ j v, (j, v) ∈ table.items →
      (Sum.inl j, Carry.oldAt (e J K X d B m t.p) v) ∈ next.items := by
  exact Carry.Menu.next table (e J K X d B m t.p) Sum.inl t.preserve

#print axioms Step.menu_next
#check @Step.menu_next
end OrbitRows.Splice.Geo.Assembly
