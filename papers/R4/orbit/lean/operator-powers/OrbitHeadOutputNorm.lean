import OrbitHeadOutput

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames
open OrbitClosed OrbitClosed.Energy
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} (w : r.Frames)
    (p : Scale) (F : ∀ n, (X n → ℂ) → (X n → ℂ))

def fieldDiff (n : ℕ) (u v : X n → ℂ) := size p (w.G n (F n u - F n v))

theorem norm_field (n : ℕ) (x y : Space p) :
    ‖(w.readout p).G n (a.extendField p F n x - a.extendField p F n y)‖ =
      w.fieldDiff p F n (read p (a.i n) x) (read p (a.i n) y) := by
  change ‖changeAt p (a.i n) (w.G n) (put p (a.i n) (F n (read p (a.i n) x)) -
    put p (a.i n) (F n (read p (a.i n) y)))‖ = _
  rw [← map_sub,change_put,put_norm]
  rfl

theorem diff_read (n : ℕ) (x y : Space p) :
    size p (w.G n (read p (a.i n) x - read p (a.i n) y)) ≤
      ‖(w.readout p).G n (x-y)‖ := by
  rw [← map_sub]
  exact change_size _ _ _ _

theorem right_read (n : ℕ) (x : Space p) :
    read p (a.i n) ((r.cuts p).p n x) =
      link (a.i (n+1)) (a.i n) (read p (a.i (n+1)) x) := by
  change read p (a.i n) (put p (a.i n) (read p (a.i n) x)) = _
  rw [read_put,crop_read]

namespace Doubles
variable {w} (d : w.Doubles)

theorem left_read (n : ℕ) (x : Space p) :
    read p (a.i n) (d.slot p n x) = d.U n (read p (a.i (n+1)) x) := by
  exact read_put p _ _

#print axioms norm_field
#print axioms diff_read
#print axioms right_read
#print axioms left_read
end Doubles
end OrbitSeq.Windows.Palette.Corrections.Frames
