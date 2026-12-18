import OrbitSeqTail

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Copies
open OrbitRows OrbitLimit Filter
variable {I J : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)] {a : Windows I}
    {g : a.Copies J} {m : ℕ} {e b : ℝ} {U V : Op (I m)} {s : Finset ℕ} {c : ℕ → ℂ}

/-- A finite head estimate measured in the chosen sequence norm is
exactly the required estimate for a target already in the window. -/
theorem Fit.write (h : g.Fit m e b U V s c) (p : Scale) (x y : Space p) {d : ℝ}
    (hy : cut p (a.i m) y = y)
    (hw : size p (U (read p (a.i m) x) - read p (a.i m) y) ≤ d) :
    ∃ l : Lift (a.tower p).sections m e b,
      ‖l.U ((a.tower p).sections.P m x) - y‖ ≤ d := by
  obtain ⟨l,hu,_⟩ := h.lift_exists p
  refine ⟨l,?_⟩
  rw [hu]
  change ‖lift p (a.i m) U (cut p (a.i m) x) - y‖ ≤ d
  rw [lift_cut,← hy]
  change ‖put p (a.i m) (U (read p (a.i m) x)) - put p (a.i m) (read p (a.i m) y)‖ ≤ d
  rw [← map_sub,put_norm]
  exact hw

/-- The same finite target persists across later windows. The tail
budget depends only on the batch `r`, not on the later stage `j`. -/
theorem write_eventually (g : a.Copies J) (p : Scale) (x y : Space p)
    (E B D : ℕ → ℝ) (hy : ∃ n, cut p (a.i n) y = y)
    (hw : ∀ᶠ r in atTop, ∀ᶠ j in atTop, ∃ (U V : Op (I j)) (s : Finset ℕ) (c : ℕ → ℂ),
      g.Fit j (E j) (B r) U V s c ∧
      size p (U (read p (a.i j) x) - read p (a.i j) y) ≤ D r) :
    ∀ᶠ r in atTop, ∀ᶠ j in atTop, ∃ l : Lift (a.tower p).sections j (E j) (B r),
      ‖l.U ((a.tower p).sections.P j x) - y‖ ≤ D r := by
  obtain ⟨n,hn⟩ := hy
  filter_upwards [hw] with r hr
  filter_upwards [hr,eventually_ge_atTop n] with j h hj
  obtain ⟨U,V,s,c,hf,he⟩ := h
  exact hf.write p x y (by simpa only [hn] using (cut_nested p _ _ (a.nested hj) y).2) he

#print axioms Fit.write
#print axioms write_eventually
end OrbitSeq.Windows.Copies
