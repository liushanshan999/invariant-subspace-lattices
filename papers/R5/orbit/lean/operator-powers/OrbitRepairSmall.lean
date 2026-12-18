import OrbitRepair

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Repair
open OrbitSeq OrbitInsert Build Carry Module
variable {J X Y : Type} [DecidableEq J] [Fintype J]
    {d m l N : ℕ} (u : Basis (J × Fin d) ℂ (Y → ℂ)) (h : N+l = d)
    (q : Fin m → Rule J) (s t : ℂ)
    (R : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ))

def base (V : Type) (R : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ)) (k : Bool) :=
  (R k).comp (crop Y V)

def corrected (I : Finset J) (k : Bool) := (R k).comp (retreat u h q s t I)

def delta (I : Finset J) (k : Bool) :=
  corrected u h q s t R I k - base (Slots J m l) R k

theorem delta_eq (I : Finset J) (k : Bool) :
    delta u h q s t R I k = ((R k).comp (repair u h q s t I)).comp (freshPart Y _) := by
  apply LinearMap.ext
  intro v
  rw [delta,LinearMap.sub_apply,corrected,LinearMap.comp_apply,retreat,LinearMap.add_apply,
    map_add,base,LinearMap.comp_apply,add_sub_cancel_left]
  rfl

theorem delta_old (I : Finset J) (k : Bool) (x : Y → ℂ) :
    delta u h q s t R I k (includeOld Y _ x) = 0 := by
  rw [delta,LinearMap.sub_apply,corrected,LinearMap.comp_apply,retreat_old]
  exact sub_self _

theorem delta_fixed (H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)) (I : Finset J) (k : Bool) :
    (delta u h q s t R I k).comp (extendChart H _).symm.toLinearMap =
      delta u h q s t R I k := by
  rw [delta_eq]
  rfl

variable [Fintype X] [Fintype Y] [DecidableEq Y]
    {u h q s t R} {G : Op X} {β : ℝ}

/-- The stronger factor 1/8 is retained before using the half-budget. -/
theorem tight (small : SmallRead u h q t R G s β) (hb : 0 ≤ β)
    (H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)) (I : Finset J) (k : Bool) :
    Control G (extendChart H (Slots J m l)) (delta u h q s t R I k) (β/8) := by
  refine ⟨?_,?_,delta_fixed _ _ _ _ _ _ _ _ _⟩
  · rw [delta_eq]
    exact fresh_bound (A := (R k).comp (repair u h q s t I)) (small I k).1
      (div_nonneg hb (by norm_num)) Y
  rw [delta_eq]
  exact fresh_bound (A := G.comp ((R k).comp (repair u h q s t I))) (small I k).2
    (div_nonneg hb (by norm_num)) Y

theorem control (small : SmallRead u h q t R G s β) (hb : 0 ≤ β)
    (H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)) (I : Finset J) (k : Bool) :
    Control G (extendChart H (Slots J m l)) (delta u h q s t R I k) (β/2) := by
  have est := tight small hb H I k
  have hle : β/8 ≤ β/2 := by linarith only [hb]
  exact ⟨est.small.mono hle,est.cross.mono hle,est.fixed⟩

#print axioms delta_eq
#print axioms delta_old
#print axioms delta_fixed
#print axioms tight
#print axioms control
end OrbitRows.Splice.Geo.Repair
