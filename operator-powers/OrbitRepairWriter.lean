import OrbitRepairSmall
import OrbitGeoRetract

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Repair
open OrbitSeq OrbitInsert Build Carry Module

variable {J X Y : Type}

/-- The two corrected readings agree with their plain readings on the
physical input. Both their physical and their auxiliary errors are small. -/
structure Ports [Fintype X] [Fintype Y] [DecidableEq Y]
    (G : Op X) (H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)) (β : ℝ)
    (P : (X → ℂ) →ₗ[ℂ] (Y → ℂ))
    (F : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ))
    (B : Finset J → Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ)) : Prop where
  skip : ∀ I k x, (B I k - F k) (P x) = 0
  ctrl : ∀ I k, Control G H (B I k - F k) (β/2)

variable [Fintype J] [DecidableEq J] [Fintype X]
    {d c B N l m : ℕ}
    [Fintype (Dock J Y d c B)] [DecidableEq (Dock J Y d c B)]
    {b : Basis (J × Fin d) ℂ (X → ℂ)}
    {f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ)}
    {u : Basis (J × Fin (Length (d*c) B)) ℂ (Dock J Y d c B → ℂ)}
    {h : N+l = Length (d*c) B} {q : Fin m → Rule J} {s t : ℂ}
    {G : Op X} {β : ℝ}

theorem writer (small : SmallRead u h q t (readEnd b f c B) G s β) (hb : 0 ≤ β)
    (H : (Dock J Y d c B → ℂ) ≃ₗ[ℂ] (Dock J Y d c B → ℂ)) :
    Ports G (extendChart H (Slots J m l)) β (diagonalIn b f c B m l)
      (base (Slots J m l) (readEnd b f c B)) (back b f u h q s t) := by
  refine ⟨?_,control small hb H⟩
  intro I k x
  exact delta_old u h q s t (readEnd b f c B) I k
    ((putEnd b f c B false + putEnd b f c B true) x)

#print axioms writer
end OrbitRows.Splice.Geo.Repair
