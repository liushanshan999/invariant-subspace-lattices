import OrbitGaugeDeliver
import OrbitGrowthCarry
import OrbitGeoWriter

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Writer
open OrbitSeq Build OrbitInsert Carry
attribute [local instance] dockDec writerDec

theorem sizes (B m : ℕ) {d c : ℕ} (hd : 1 < d) (hc : d+2 < c) :
    d < sizeOfStep d c B m ∧ B+2 < sizeOfStep d c B m ∧ d*c ≤ sizeOfStep d c B m := by
  have h := Nat.le_mul_of_pos_left c (Nat.zero_lt_of_lt hd)
  unfold sizeOfStep Length
  omega

local instance sideEq {J : Type} [DecidableEq J] (d c B m : ℕ) :
    DecidableEq (Side J d c B m) :=
  letI : DecidableEq (Extra (J × Bool) d c) := inferInstance
  letI : DecidableEq (Bank J (d*c) B) := inferInstance
  letI : DecidableEq (Slots J m (d*c+2)) := inferInstance
  inferInstance

def L (J : Type) [Fintype J] [DecidableEq J] (d c B m : ℕ) (ρ : ℂ) :
    Op (Side J d c B m) :=
  paired (paired (refTail (J × Bool) d d c (fun i => d-i) ρ) 0) 0

variable {d c B m : ℕ} {ρ : ℂ} {r ζ : ℝ}

theorem shift (J : Type) [Fintype J] [DecidableEq J] (c B m : ℕ)
    (hρ : 1 < ‖ρ‖) (hp : ‖ρ‖^d ≤ 2) (k : ℕ) (hk : 0 < k) (hkd : k < d) :
    Good (L J d c B m ρ ^ k) 2 := by
  have h : Good (refTail (J × Bool) d d c (fun i => d-i) ρ ^ k) 2 :=
    Bound.mono ((ref_tail_good _ _ _ _ _ hρ.le).power k)
      ((pow_le_pow_right₀ hρ.le hkd.le).trans hp)
  have h₂ : (0 : ℝ) ≤ 2 := by norm_num
  exact pad_power hk h₂ (pad_power hk h₂ h)

theorem estimate {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    {T A : Op X} {W : Op (Place J (X ⊕ X) d c B m)}
    (hd : 1 < d) (hρ : 1 < ‖ρ‖) (hr : ‖ρ‖ ≤ r) (ht : Good T r) (ha : Good A r)
    (low : Stable W (paired (paired (paired (paired T A)
      (refTail (J × Bool) d d c (fun i => d-i) ρ)) 0) 0) d ζ) :
    Good W (r+ζ) ∧ Stable W (diag (route J X d c B m) T A (L J d c B m ρ)) d ζ := by
  have hr₀ := (norm_nonneg ρ).trans hr
  have ta : Good (paired T A) r := by simpa only [max_self] using paired_good ht ha
  have tl := Bound.mono (ref_tail_good (J × Bool) d d c (fun i => d-i) hρ.le) hr
  have h : Good (paired (paired T A) (refTail (J × Bool) d d c (fun i => d-i) ρ)) r := by
    simpa only [max_self] using paired_good ta tl
  refine ⟨Growth.stable_good low hd (Growth.pad_good (Growth.pad_good h hr₀) hr₀),?_⟩
  rw [route,L,diag_append,diag_append,diag_first]
  exact low

#print axioms sizes
#print axioms shift
#print axioms estimate
end OrbitRows.Splice.Geo.Writer
