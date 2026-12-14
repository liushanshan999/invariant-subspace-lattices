import OrbitGrowthDual

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Growth
open Module Build OrbitInsert
variable {J K X : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype X] [DecidableEq X] {d c B m : ℕ}

attribute [local instance] dockEq stepEq spaceEq

def head (J K X : Type) (d c B m : ℕ) : X ↪ Space J K X d c B m where
  toFun x := .inl (.inl (.inl (.inl (.inl x))))
  inj' := by intro x y h; simpa using h

abbrev Track (J : Type) (d c : ℕ) := Extra (J × Bool) d c

def base (J K : Type) (d c B m : ℕ) (T T' : Op X) (L : Op (Track J d c)) :
    Op (Space J K X d c B m) := paired (paired (paired (paired (paired T T') L) 0) 0) 0

theorem base_good {T T' : Op X} {L : Op (Track J d c)} {r : ℝ}
    (hr : 0 ≤ r) (ht : Good T r) (ht' : Good T' r) (hl : Good L r) :
    Good (base J K d c B m T T' L) r := by
  have h := paired_good (paired_good ht ht') hl
  rw [max_self,max_self] at h
  exact pad_good (pad_good (pad_good h hr) hr) hr

variable (b : Basis (J × Fin d) ℂ (X → ℂ)) (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ))
    {a : ℂ} (ha : a ≠ 0)

omit [Fintype J] [Fintype X] in
theorem head_units (K : Type) [DecidableEq K] (c B m : ℕ) (x : X) :
    push J K (Length (d*c) B) m (both b (doubleBasis b (physical G ha)) c B)
      (unitCol x) = unitCol (head J K X d c B m x) := by
  rw [push_physical b K c B m G ha]
  simp only [include_unit]
  rfl

omit [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] in
theorem head_action (T T' : Op X) (L : Op (Track J d c)) (x : X → ℂ) :
    let P := push J K (Length (d*c) B) m (both b (doubleBasis b (physical G ha)) c B)
    base J K d c B m T T' L (P x) = P (T x) := by
  intro P
  rw [show P x = _ from push_physical b K c B m G ha x,
    show P (T x) = _ from push_physical b K c B m G ha (T x)]
  simp only [base,paired_old]

#print axioms base_good
#print axioms head_units
#print axioms head_action
end OrbitRows.Splice.Geo.Growth
