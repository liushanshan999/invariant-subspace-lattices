import OrbitReaderScale
import OrbitGaugeWrite

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy OrbitRows OrbitRows.Splice.Geo
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (p : Scale) (N : ℕ) {i : P} {j : ℕ}

def sample (t : Traces (r.cuts p) i j) (v : X j → ℂ) :=
  minGap t.J t.nonempty (fun I z => d.lens p N ((r.cuts p).prod N j I z))
    (fun I => d.lens p N '' ((r.cuts p).L N I : Set (Space p))) (put p (a.i j) v)

theorem sample_bound (I : Idl P) (hj : N ≤ j) (x y : X j → ℂ) :
    dist (d.lens p N ((r.cuts p).prod N j I (put p (a.i j) x)))
      (d.lens p N ((r.cuts p).prod N j I (put p (a.i j) y))) ≤
      2 * size p (w.G j (x-y)) := by
  let c := r.cuts p
  let q := w.readout p
  rw [d.lens_dist,← map_sub,← map_sub]
  apply (div_le_self (norm_nonneg _) (d.factor_bounds p N).1).trans
  apply (c.chart_bound q.G q.restrict q.small N j I hj (put p (a.i j) (x-y))).trans
  have hb : 1 + (c.b N - c.b j) ≤ 2 := by linarith only [c.dec (Nat.zero_le N),c.cap,c.pos j]
  apply mul_le_mul hb _ (norm_nonneg _) (by norm_num)
  change ‖changeAt p (a.i j) (w.G j) (put p (a.i j)
    (read p (a.i j) (put p (a.i j) (x-y))))‖ ≤ _
  rw [read_put,change_put,put_norm]

/-- A single bound suffices before the starting window, exponent, and
representatives have been chosen. Only the current chart is charged. -/
theorem sample_signal (t : Traces (r.cuts p) i j) (c : J j) (hc : f.label j c = i)
    (hj : N ≤ j) {D : ℝ} (hd : 0 ≤ D) (hD : Good (w.G j).toLinearMap D) :
    Carry.Signal (f.basis j) (Set.range (marks (f.label j))) c
      (1+2*Fintype.card (X j)*D) (d.sample p N t) := by
  refine ⟨?_,fun _ => Finset.le_inf' t.nonempty _ (fun _ _ => Metric.infDist_nonneg),?_⟩
  · intro x y
    rw [Real.norm_eq_abs,sample,sample]
    apply min_change
    intro I _
    apply (d.sample_bound p N I hj x y).trans
    rw [dist_eq_norm]
    have hz : size p (w.G j (x-y)) ≤ D * (Fintype.card (X j) * ‖x-y‖) :=
      (good_size p _ hd hD _).trans (mul_le_mul_of_nonneg_left (Carry.size_le_sup p _) hd)
    apply (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [add_mul,one_mul]
    exact (le_of_eq (by ring : 2*(D*(Fintype.card (X j)*‖x-y‖)) =
        2*Fintype.card (X j)*D*‖x-y‖)).trans (le_add_of_nonneg_left (norm_nonneg _))
  rintro _ ⟨I,rfl⟩ miss x hx
  have hi : I.val i ≠ true := fun h => miss ((mark_iff _ _ _).mpr (hc.symm ▸ h))
  exact t.vanishes hj I hi _ ⟨x,hx,rfl⟩ (d.lens p N)

#print axioms sample_bound
#print axioms sample_signal
#check @sample_signal
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
