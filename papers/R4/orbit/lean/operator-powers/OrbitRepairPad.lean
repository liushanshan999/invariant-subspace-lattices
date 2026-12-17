import OrbitRepairSmall

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Repair
open OrbitSeq OrbitInsert Build Carry Module
variable {J X Y : Type} [DecidableEq J] [Fintype J]
    {d m l N : ℕ} (u : Basis (J × Fin d) ℂ (Y → ℂ)) (h : N+l = d)
    (q : Fin m → Rule J) (s t : ℂ)
    (R : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ))

theorem delta_pad_old (I : Finset J) (k : Bool) (W : Type) (x : Y → ℂ) :
    (delta u h q s t R I k).comp (crop _ W) (includeOld _ W (includeOld Y _ x)) = 0 :=
  delta_old u h q s t R I k x

theorem delta_pad (I : Finset J) (k : Bool) (W : Type) :
    (corrected u h q s t R I k).comp (crop _ W) -
      (base (Slots J m l) R k).comp (crop _ W) =
      (delta u h q s t R I k).comp (crop _ W) := rfl

variable [Fintype X] [Fintype Y] [DecidableEq Y]
    {u h q s t R} {G : Op X} {β : ℝ}

theorem control_pad (small : SmallRead u h q t R G s β) (hb : 0 ≤ β)
    (H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)) (I : Finset J) (k : Bool)
    (W : Type) [Fintype W] [DecidableEq W] :
    Control G (extendChart (extendChart H (Slots J m l)) W)
      ((corrected u h q s t R I k).comp (crop _ W) -
        (base (Slots J m l) R k).comp (crop _ W)) (β/2) :=
  (control small hb H I k).pad W (div_nonneg hb (by norm_num))

#print axioms delta_pad_old
#print axioms delta_pad
#print axioms control_pad
end OrbitRows.Splice.Geo.Repair
