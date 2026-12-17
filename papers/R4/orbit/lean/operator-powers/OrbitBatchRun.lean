import OrbitBatchAdvance

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy OrbitRows.Splice.Geo OrbitRows.Splice.Geo.Carry Filter
variable {X J Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)]
    {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (g : a.Copies Z) (G : ∀ n, (X n → ℂ) ≃ₗ[ℂ] (X n → ℂ))
    (C A R : ℕ → ℝ) (F : ∀ n, Bool → (X (n+1) → ℂ) →ₗ[ℂ] (X n → ℂ))
    (table : ∀ n, Menu (f.basis n)) (ha : ∀ n, (Round.a n : ℂ) ≠ 0)

/-- Every scale uses the same finite menus, interpolation bounds and
matrix data. The trajectories of the fields may depend on the scale. -/
theorem prepared_menu (chart : ∀ n, Chart (G n) (C n)) (pos : ∀ n, 0 ≤ A n)
    (eqG : w.G = G) (eqA : ∀ n, g.A n = (G n).conj (a.T n))
    (left : ∀ n, d.U n = F n false)
    (right : ∀ n, F n true = link (a.i (n+1)) (a.i n))
    (paired : ∀ n u v, d.pack n u v = pairAt (g.r n).e (G n) (ha n) u v)
    (old : ∀ n, oldAt (g.r n).e = link (a.i n) (a.i (n+1)))
    (move : ∀ n (j : J n), ∃ k, f.label (n+1) k = f.label n j ∧
      ∀ v, (j,v) ∈ (table n).items → (k,oldAt (g.r n).e v) ∈ (table (n+1)).items)
    (run : ∀ n, menuStep g G C A R F table ha r.β n) : ∀ p, d.Prepared g p := by
  subst G
  intro p
  refine d.prepared g (menuBox f A R) p ⟨fun n => Box.zero _ _ _ (pos n) _,?_,?_,?_⟩
  · intro n U hu
    exact menu_bound (chart n) (pos n) hu
  · intro n U hu
    exact menu_fit g (eqA (n+1)) (run n) hu
  intro i _ y hy
  filter_upwards [menu_late g table old move p i y hy] with n hn
  obtain ⟨j,hj,hv⟩ := hn
  intro N L hN hL on t U hu
  exact d.menu_advance g p t y (chart n) (left n) (right n) (paired n) (run n)
    j hj hv hN hL on hu

#print axioms prepared_menu
#check @prepared_menu
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
