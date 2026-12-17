import OrbitBatchPrepared
import OrbitGaugeAdvance

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy OrbitRows OrbitRows.Splice.Geo OrbitRows.Splice.Geo.Carry Filter
variable {X J Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)]
    {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (g : a.Copies Z) (G : ∀ n, (X n → ℂ) ≃ₗ[ℂ] (X n → ℂ))
    (C A R : ℕ → ℝ) (F : ∀ n, Bool → (X (n+1) → ℂ) →ₗ[ℂ] (X n → ℂ))
    (table : ∀ n, Menu (f.basis n)) (ha : ∀ n, (Round.a n : ℂ) ≠ 0)

def menuBox (f : a.Palette J P) (A R : ℕ → ℝ) (n : ℕ) (U : (X n → ℂ) → Act (X n)) :=
  Box (f.basis n) (a.T n) (Fintype.card (J n × Bool)) U (A n) (R n)

def menuStep (β : ℕ → ℝ) (n : ℕ) :=
  Advances (table n) (Set.range (marks (f.label n))) (1+2*Fintype.card (X n)*C n)
    (n ∉ Set.range Round.ordinary) (g.r n).e (G n) (ha n) (G (n+1)) (F n)
    (f.basis (n+1)) (a.T n) (a.T (n+1)) (Fintype.card (J n × Bool))
    (Fintype.card (J (n+1) × Bool)) n (A n) (R n) (A (n+1)) (R (n+1)) (β n - β (n+1))

/-- The original basis vector is present, with its original colour,
at every subsequent layer. No new expansion in the current basis is needed. -/
theorem menu_late
    (old : ∀ n, oldAt (g.r n).e = link (a.i n) (a.i (n+1)))
    (move : ∀ n (j : J n), ∃ k, f.label (n+1) k = f.label n j ∧
      ∀ v, (j,v) ∈ (table n).items → (k,oldAt (g.r n).e v) ∈ (table (n+1)).items)
    (p : Scale) (i : P) (y : Space p) (hy : y ∈ f.color p i) :
    ∀ᶠ n in atTop, ∃ j, f.label n j = i ∧ (j,read p (a.i n) y) ∈ (table n).items := by
  obtain ⟨m,j,k,hj,rfl⟩ := hy
  filter_upwards [eventually_ge_atTop m] with n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [read_put]
    exact ⟨j,hj,(table m).full j k⟩
  | succ n hn ih =>
    obtain ⟨l,hl,hv⟩ := ih
    obtain ⟨b,hb,keep⟩ := move n l
    have h := keep _ hv
    rw [old,← read_link p,read_link p (a.i m),put_link p _ _ (a.nested hn)] at h
    exact ⟨b,hb.trans hl,h⟩

#print axioms menu_late
#check @menuBox
#check @menuStep
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
