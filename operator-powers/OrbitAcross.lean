import OrbitRectangle

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Layout
variable {J E : Type*} [AddCommGroup E] [Module ℂ E] [Fintype J]
  {n c d : ℕ} (l : Layout J E (n+2) c)

theorem row_cross (a : J) {j i : ℕ} (hj : j+1 < n+2) (hi : i < c) :
    (l.Y ^ c) (l.h a j i) = l.h a (j+1) i := by
  rw [← l.orbit a (by omega : j < n+2) hi, across, l.orbit a hj hi]

theorem gap_cross (rect : ∀ j, l.width j = d) (a : J) {j i : ℕ}
    (hj : j < n+2) (hd : d ≤ i) (hi : i < c) :
    (l.Y ^ c) (l.atom a j i) =
      if j+1 < n+2 then l.atom a (j+1) i else 0 := by
  apply smul_right_injective E (mul_ne_zero l.hu (pow_ne_zero i l.hρ))
  dsimp only
  rw [← map_smul, ← l.gap a (by rw [rect]; exact hd)]
  split
  · rename_i h
    rw [l.row_cross a h hi, l.gap a (by rw [rect]; exact hd)]
  · rw [← l.orbit a hj hi, across, show j+1 = n+2 by omega,
        beyond _ _ _ (l.stop a (by omega)), smul_zero]

theorem head_cross (rect : ∀ j, l.width j = d) (a : J) {k i : ℕ}
    (hk : k < n) (hi : i < d) (ratio : l.g (k+1) = l.g k * 4) :
    (l.Y ^ c) (l.atom a (k+1) i) = (4:ℂ) • l.atom a (k+2) i := by
  have room := l.room 0
  rw [rect] at room
  have eq (j : ℕ) (hj : j ≤ n) :
      defect l.Y (l.h a 0 0) c l.A l.B j i = l.g j • l.atom a (j+1) i := by
    rw [defect, l.orbit _ (by omega) (by omega), l.orbit _ (by omega) (by omega),
      l.orbit _ (by omega) (by omega), l.head _ (by rw [rect]; exact hi)]
  exact head_across l.Y _ c (l.hg k) (eq k hk.le) (by rw [← ratio]; exact eq (k+1) hk)

#print axioms row_cross
#print axioms gap_cross
#print axioms head_cross
end OrbitRows.Layout
