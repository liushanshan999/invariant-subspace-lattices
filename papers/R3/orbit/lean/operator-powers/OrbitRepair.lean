import OrbitGaugeChart
import OrbitGeoControl

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Repair
open OrbitSeq OrbitInsert Build Carry Finset
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    {A : (Y → ℂ) →ₗ[ℂ] (X → ℂ)} {b : ℝ}

/-- Precomposing with restriction does not increase either matrix sum.
The added input columns are all zero. -/
theorem crop_bound (h : Bound (coeff A) b) (hb : 0 ≤ b)
    (V : Type) [Fintype V] [DecidableEq V] :
    Bound (coeff (A.comp (crop Y V))) b := by
  have left (y : Y) : coeff (A.comp (crop Y V)) (.inl y) = coeff A y := by
    apply congrArg A
    funext i
    change (if (Sum.inl i : Y ⊕ V) = .inl y then (1 : ℂ) else 0) = _
    simp
  have right (v : V) : coeff (A.comp (crop Y V)) (.inr v) = 0 := by
    have hz : crop Y V (unitCol (.inr v)) = 0 := by
      funext i
      change unitCol (.inr v : Y ⊕ V) (.inl i) = 0
      simp [unitCol]
    change A (crop Y V (unitCol (.inr v))) = _
    rw [hz,map_zero]
  constructor
  · rintro (y|v)
    · rw [left]
      exact h.1 y
    simpa only [right,Pi.zero_apply,norm_zero,sum_const_zero] using hb
  intro x
  rw [Fintype.sum_sum_type]
  simpa only [left,right,Pi.zero_apply,norm_zero,sum_const_zero,add_zero] using h.2 x

theorem fresh_bound (h : Bound (coeff A) b) (hb : 0 ≤ b)
    (V : Type) [Fintype V] [DecidableEq V] :
    Bound (coeff (A.comp (freshPart V Y))) b := by
  have left (v : V) : coeff (A.comp (freshPart V Y)) (.inl v) = 0 := by
    have hz : freshPart V Y (unitCol (.inl v)) = 0 := by
      funext i
      change unitCol (.inl v : V ⊕ Y) (.inr i) = 0
      simp [unitCol]
    change A (freshPart V Y (unitCol (.inl v))) = _
    rw [hz,map_zero]
  have right (y : Y) : coeff (A.comp (freshPart V Y)) (.inr y) = coeff A y := by
    apply congrArg A
    funext i
    change (if (Sum.inr i : V ⊕ Y) = .inr y then (1 : ℂ) else 0) = _
    simp
  constructor
  · rintro (v|y)
    · simpa only [left,Pi.zero_apply,norm_zero,sum_const_zero] using hb
    rw [right]
    exact h.1 y
  intro x
  rw [Fintype.sum_sum_type]
  simpa only [left,right,Pi.zero_apply,norm_zero,sum_const_zero,zero_add] using h.2 x

/-- A correction large enough for both frames without any conditioning
factor from the new change of basis. -/
structure Control (G : Op X) (H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ))
    (D : (Y → ℂ) →ₗ[ℂ] (X → ℂ)) (b : ℝ) : Prop where
  small : Bound (coeff D) b
  cross : Bound (coeff (G.comp D)) b
  fixed : D.comp H.symm.toLinearMap = D

variable {G : Op X} {H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)}

theorem Control.aux (h : Control G H A b) :
    Bound (coeff (G.comp (A.comp H.symm.toLinearMap))) b := by
  rw [h.fixed]
  exact h.cross

theorem Control.pad (h : Control G H A b) (W : Type) [Fintype W] [DecidableEq W]
    (hb : 0 ≤ b) : Control G (extendChart H W) (A.comp (crop Y W)) b := by
  refine ⟨crop_bound h.small hb W,crop_bound h.cross hb W,?_⟩
  exact congrArg (fun L : (Y → ℂ) →ₗ[ℂ] (X → ℂ) => L.comp (crop Y W)) h.fixed

#print axioms crop_bound
#print axioms fresh_bound
#print axioms Control.aux
#print axioms Control.pad
end OrbitRows.Splice.Geo.Repair
