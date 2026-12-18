import OrbitReaderMix
import OrbitReaderValue

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy OrbitRows.Splice.Geo
open scoped ENNReal
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (p : Scale) {n j : ℕ}

theorem target_decreases (h : d.Packed) (hj : n ≤ j) (v : X n → ℂ) :
    size p (w.G j (link (a.i n) (a.i j) v)) / d.factor p j ≤
      size p (w.G n v) / d.factor p n := by
  induction j, hj using Nat.le_induction with
  | base => rw [← read_link p,read_put]
  | succ j hj ih =>
    have he : link (a.i n) (a.i (j+1)) v =
        link (a.i j) (a.i (j+1)) (link (a.i n) (a.i j) v) := by
      rw [← read_link p (a.i j),put_link p _ _ (a.nested hj),read_link]
    rw [he]
    exact (d.packed_step p h _ _).trans ih

/-- This constant is independent of the exponent and of all future
windows, including the number and duration of later batches. -/
theorem target_bound (h : d.Packed) (hj : n ≤ j) (v : X n → ℂ) :
    ‖(w.readout p).G j (put p (a.i n) v)‖ ≤
      (Fintype.card (X n) * ‖w.G n v‖) * d.factor p j := by
  change ‖changeAt p (a.i j) (w.G j) (put p (a.i n) v)‖ ≤ _
  rw [← put_link p _ _ (a.nested hj),change_put,put_norm]
  apply (div_le_iff₀ (zero_lt_one.trans_le (d.factor_bounds p j).1)).mp
  exact (d.target_decreases p h hj v).trans
    ((div_le_self (size_nonneg _ _) (d.factor_bounds p n).1).trans (Carry.size_le_sup p _))

theorem target_finite (h : d.Packed) (hp : p.val ≠ ∞) (hj : n ≤ j) (v : X n → ℂ) :
    ‖(w.readout p).G j (put p (a.i n) v)‖ ≤
      (Fintype.card (X n) * ‖w.G n v‖) * (d.slots p hp).C j := by
  simpa only [factor,dif_neg hp] using d.target_bound p h hj v

theorem target_sup (h : d.Packed) (hp : p.val = ∞) (hj : n ≤ j) (v : X n → ℂ) :
    ‖(w.readout p).G j (put p (a.i n) v)‖ ≤ Fintype.card (X n) * ‖w.G n v‖ := by
  simpa only [factor,dif_pos hp,mul_one] using d.target_bound p h hj v

theorem target_cut (hj : n ≤ j) (v : X n → ℂ) :
    cut p (a.i j) (put p (a.i n) v) = put p (a.i n) v := by
  rw [cut,ContinuousLinearMap.comp_apply,read_link,put_link p _ _ (a.nested hj)]

theorem cut_aux (j : ℕ) (x : Space p) :
    ‖(w.readout p).G j ((r.cuts p).p j x)‖ ≤ ‖(w.readout p).G j x‖ := by
  change ‖changeAt p (a.i j) (w.G j) (put p (a.i j) (read p (a.i j) x))‖ ≤ _
  rw [change_put,put_norm]
  exact change_size p (a.i j) (w.G j) x

#print axioms target_decreases
#print axioms target_bound
#print axioms target_finite
#print axioms target_sup
#print axioms target_cut
#print axioms cut_aux
#check @target_bound
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
