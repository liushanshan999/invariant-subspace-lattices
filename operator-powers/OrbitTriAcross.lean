import OrbitDiagonalRows

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Layout
variable {J E : Type} [AddCommGroup E] [Module ℂ E] [Fintype J]
    {d c : ℕ} {l : Layout J E d c}

structure Triangle (l : Layout J E d c) : Prop where
  width : ∀ j, l.width j = d-j
  zero : l.A = 0
  constant : ∀ j, l.g (j+1) = l.g j

namespace Triangle
variable (t : l.Triangle)
include t

/-- The recurrence remains valid at the bottom of the triangle:
the first row outside the grid is identically zero. -/
theorem cross (a : J) {j i : ℕ} (hj : j < d) (hi : i < c) :
    (l.Y ^ c) (l.h a j i) = l.h a (j+1) i := by
  rw [← l.orbit a hj hi, across]
  by_cases h : j+1 < d
  · exact l.orbit a h hi
  rw [show j+1 = d by omega, beyond _ _ _ (l.stop a (by omega)),
    l.gap a (by rw [t.width]; omega), atom,dif_neg (by omega),smul_zero]

theorem gap_move (a : J) {j i : ℕ} (hj : j < d) (hi : i < c) (hw : d ≤ j+i) :
    (l.Y ^ c) (l.atom a j i) = l.atom a (j+1) i := by
  apply smul_right_injective E (mul_ne_zero l.hu (pow_ne_zero i l.hρ))
  dsimp only
  rw [← map_smul,← l.gap a (by rw [t.width]; omega),t.cross a hj hi,
    l.gap a (by rw [t.width]; omega)]

theorem head_move (a : J) {j i : ℕ} (hw : j+1+i < d) :
    l.g j • (l.Y ^ c) (l.atom a (j+1) i) =
      l.h a (j+2) i - l.B • l.h a (j+1) (i+1) := by
  have h := l.room 0
  rw [t.width] at h
  rw [← map_smul,← l.head a (by rw [t.width]; omega),t.zero,zero_smul,zero_add,
    map_sub,map_smul,t.cross a (by omega) (by omega),t.cross a (by omega) (by omega)]

theorem head_move_inside (a : J) {j i : ℕ} (hw : j+2+i < d) :
    (l.Y ^ c) (l.atom a (j+1) i) = l.atom a (j+2) i := by
  apply smul_right_injective E (l.hg j)
  dsimp only
  have e := l.head a (j := j+1) (i := i) (by rw [t.width]; omega)
  rw [t.zero,zero_smul,zero_add,t.constant] at e
  rw [t.head_move a (by omega),e]

theorem old_move (a : J) {i : ℕ} (hi : i < d) :
    (l.Y ^ c) (l.atom a 0 i) - l.B • l.D (l.atom a 0 i) =
      if i+1 < d then l.g 0 • l.atom a 1 i else l.h a 1 i := by
  have h := l.room 0
  rw [t.width] at h
  have e := t.cross a (j := 0) (i := i) (by omega) (by omega)
  rw [Layout.h,if_pos (by rw [t.width]; omega)] at e
  rw [e,l.ref_at a (by omega) (by omega),t.width,Nat.sub_zero,if_pos hi]
  split
  · rename_i v
    have f := l.head a (j := 0) (i := i) (by rw [t.width]; omega)
    rw [t.zero,zero_smul,zero_add,show l.h a 0 (i+1) = l.atom a 0 (i+1) by
      rw [Layout.h,if_pos (by rw [t.width]; omega)]] at f
    simpa only [zero_add] using f
  · rw [smul_zero,sub_zero]

#print axioms cross
#print axioms gap_move
#print axioms head_move
#print axioms head_move_inside
#print axioms old_move
end Triangle
end OrbitRows.Layout
