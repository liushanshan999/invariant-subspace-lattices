import OrbitHeadSlots

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open OrbitRows OrbitClosed
open scoped ENNReal

theorem mixed_input {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F H : E →L[ℂ] E) (x y u : E) {b : ℝ} (h₁ : ‖F u‖ ≤ b * ‖x‖)
    (h₂ : ‖F (u-y)‖ ≤ b * ‖H (u-y)‖) :
    ‖F y‖ ≤ b * (‖x‖ + ‖H (u-y)‖) := by
  rw [mul_add]
  have q := (norm_sub_le (F u) (F (u-y))).trans (add_le_add h₁ h₂)
  rw [← map_sub,sub_sub_cancel] at q
  exact q

theorem mixed_rect (p : Scale) {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (i : X ↪ ℕ) (j : Y ↪ ℕ) (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) (H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ))
    (D : (Y → ℂ) →ₗ[ℂ] (X → ℂ)) {b : ℝ} (hb : 0 ≤ b)
    (cross : Bound (coeff (G.toLinearMap.comp D)) b)
    (small : Bound (coeff (G.toLinearMap.comp (D.comp H.symm.toLinearMap))) b)
    (x y : Space p) :
    ‖changeAt p i G (liftRect p j i D y)‖ ≤
      b * (‖x‖ + ‖changeAt p j H (cut p j x - y)‖) := by
  refine mixed_input ((changeAt p i G).comp (liftRect p j i D))
    (changeAt p j H) x y (cut p j x) ?_ (change_rect p i G j H D hb small _)
  change ‖changeAt p i G (put p i (D (read p j (put p j (read p j x)))))‖ ≤ _
  rw [read_put,change_put,put_norm]
  exact (schur p _ hb cross _).trans (mul_le_mul_of_nonneg_left (read_le p j x) hb)

namespace Windows.Palette.Corrections.Frames.Doubles
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (p : Scale)

theorem correct (n : ℕ) (I : Idl P) (y x : Space p) :
    max ‖changeAt p (a.i n) (w.G n) (d.leftFix p n I y)‖
       ‖changeAt p (a.i n) (w.G n) (r.correction p n I y)‖ ≤
      (r.β n - r.β (n+1))/2 * (‖x‖ +
        ‖changeAt p (a.i (n+1)) (w.G (n+1)) (cut p (a.i (n+1)) x - y)‖) := by
  have hb : 0 ≤ (r.β n - r.β (n+1))/2 :=
    div_nonneg (sub_nonneg.mpr (r.dec (Nat.le_succ n))) (by norm_num)
  exact max_le
    (mixed_rect p (a.i n) (a.i (n+1)) (w.G n) (w.G (n+1))
      (d.D n I) hb (d.left n I) (d.small n I) x y)
    (mixed_rect p (a.i n) (a.i (n+1)) (w.G n) (w.G (n+1))
      (r.delta n I) hb (d.cross n I) (w.small n I) x y)

def slots (hp : p.val ≠ ∞) : Slots (w.readout p) p.val.toReal where
  hp := real_one_le p hp
  a := d.t
  pos := d.pos
  cap := d.cap
  u n := (d.slot p n).toLinearMap
  left n I := (d.leftFix p n I).toLinearMap
  retreat := d.retreat_at p
  blocks := d.blocks p hp
  correct n I y _ x := d.correct p n I y x
  disjoint := d.disjoint p hp

#print axioms mixed_input
#print axioms mixed_rect
#print axioms correct
#check @slots
end Windows.Palette.Corrections.Frames.Doubles
end OrbitSeq
