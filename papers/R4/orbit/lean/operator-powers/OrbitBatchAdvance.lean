import OrbitBatchMatch

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy OrbitRows.Splice.Geo OrbitRows.Splice.Geo.Carry Filter
variable {X J Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)]
    {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (g : a.Copies Z)
    {C A R : ℕ → ℝ} {F : ∀ n, Bool → (X (n+1) → ℂ) →ₗ[ℂ] (X n → ℂ)}
    {table : ∀ n, Menu (f.basis n)} {ha : ∀ n, (Round.a n : ℂ) ≠ 0}
    {n : ℕ} {U : (X n → ℂ) → Act (X n)} (p : Scale)
    {i : P} {N L : ℕ} (t : ∀ j, Traces (r.cuts p) i j) (y : Space p)

/-- Use the menu deposit only during the active interval. The same
unconditional carry applies on all later layers, including ordinary turns. -/
theorem menu_advance (chart : Chart (w.G n) (C n)) (left : d.U n = F n false)
    (right : F n true = link (a.i (n+1)) (a.i n))
    (paired : ∀ u v, d.pack n u v = pairAt (g.r n).e (w.G n) (ha n) u v)
    (run : menuStep g w.G C A R F table ha r.β n)
    (j : J n) (hj : f.label n j = i) (hv : (j,read p (a.i n) y) ∈ (table n).items)
    (hn : N ≤ n) (hl : 0 < L) (on : n < N+L → n ∉ Set.range Round.ordinary)
    (hu : menuBox f A R n U) :
    ∃ V, menuBox f A R (n+1) V ∧ d.Advance p N L t y n U V := by
  by_cases active : n < N+L
  · have signal := d.sample_signal p N (t n) j hj hn (zero_le_one.trans chart.one) chart.fwd
    obtain ⟨V,box,err⟩ := Advances.deposit run (on active) U hu j _ hv p _ (small_price hl) _ signal
    have eq := d.menu_proposal g p t y left right paired U
      (charge (L : ℝ)⁻¹ (d.sample p N (t n))) (d.menu_price p t active)
    rw [← eq] at err
    exact ⟨V,box,err.1,err.2,fun h => (active.not_ge h).elim⟩
  obtain ⟨V,box,err,aux⟩ := Advances.carry run U hu p (read p (a.i n) y)
  have eq := d.menu_proposal g p t y left right paired U
    (fun _ => 0) (N := N) (L := L) (fun _ => by rw [priceAt,if_neg active])
  rw [← eq] at err
  exact ⟨V,box,err.1,err.2,fun _ => aux⟩

#print axioms menu_advance
#check @menu_advance
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
