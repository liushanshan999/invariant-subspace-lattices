import OrbitBatchMenu

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy OrbitRows.Splice.Geo OrbitRows.Splice.Geo.Carry Filter
variable {X J Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)]
    {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (g : a.Copies Z) {G : ∀ n, (X n → ℂ) ≃ₗ[ℂ] (X n → ℂ)}
    {C A R : ℕ → ℝ} {F : ∀ n, Bool → (X (n+1) → ℂ) →ₗ[ℂ] (X n → ℂ)}
    {table : ∀ n, Menu (f.basis n)} {ha : ∀ n, (Round.a n : ℂ) ≠ 0}
    {n : ℕ} {U : (X n → ℂ) → Act (X n)}

theorem menu_bound (chart : Chart (G n) (C n)) (pos : 0 ≤ A n)
    (h : menuBox f A R n U) : ∃ M, 0 ≤ M ∧ Aux (G n) U M := by
  have hc := zero_le_one.trans chart.one
  exact ⟨newCost (X n) (C n) * A n,by unfold newCost; positivity,Box.aux h chart⟩

theorem menu_fit (eqA : g.A (n+1) = (G (n+1)).conj (a.T (n+1)))
    (run : menuStep g G C A R F table ha r.β n) (h : menuBox f A R n U)
    (M : ℝ) (hm : 0 ≤ M) (hu : Aux (G n) U M) (x : X n → ℂ) :
    ∃ s c, g.Fit n (r.β n) M (U x).toLinearMap ((G n).conj (U x).toLinearMap) s c := by
  have le : r.β n - r.β (n+1) ≤ r.β n := sub_le_self _ ((r.cuts supScale).pos _)
  obtain ⟨s,c,hs,mass,phys,aux⟩ := ((Advances.fit run) U h x).mono le
  refine ⟨s,c,hm,fun k hk => (hs k hk).1,fun k hk => (hs k hk).2,mass,hu x,phys,?_⟩
  rw [eqA]
  exact aux

theorem small_price {L : ℕ} (hl : 0 < L) : ‖(L : ℝ)⁻¹‖ ≤ 1 := by
  have le : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hl
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ le

variable (d : w.Doubles) (p : Scale) {i : P} {N L : ℕ}
    (t : ∀ j, Traces (r.cuts p) i j) (y : Space p)

theorem menu_proposal (left : d.U n = F n false)
    (right : F n true = link (a.i (n+1)) (a.i n))
    (paired : ∀ u v, d.pack n u v = pairAt (g.r n).e (G n) (ha n) u v)
    (U : (X n → ℂ) → Act (X n)) (q : (X n → ℂ) → ℂ)
    (price : ∀ x, d.priceAt p N L t n x = q (d.U n x)) :
    d.proposal p N L t y n U =
      ideal (g.r n).e (G n) (ha n) (F n) U (read p (a.i n) y) q := by
  funext x
  rw [proposal,ideal,price,left,right,paired,paired]

theorem menu_price (h : n < N+L) (x : X (n+1) → ℂ) :
    d.priceAt p N L t n x =
      charge (L : ℝ)⁻¹ (d.sample p N (t n)) (d.U n x) := by
  rw [priceAt,if_pos h,charge,div_eq_inv_mul]

#print axioms menu_bound
#print axioms menu_fit
#print axioms small_price
#print axioms menu_proposal
#print axioms menu_price
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
