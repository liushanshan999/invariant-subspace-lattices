import OrbitReaderReady
import OrbitGaugeBox

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy OrbitRows.Splice.Geo OrbitRows.Splice.Geo.Carry Filter
variable {X J Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)]
    {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (g : a.Copies Z)
    (Allowed : ∀ n, ((X n → ℂ) → Act (X n)) → Prop) (p : Scale)
    {i : P} (N L : ℕ) (t : ∀ j, Traces (r.cuts p) i j) (y : Space p) (n : ℕ)
    (U : (X n → ℂ) → Act (X n)) (V : (X (n+1) → ℂ) → Act (X (n+1)))

def proposal (x : X (n+1) → ℂ) :=
  d.pack n (U (d.U n x) (d.U n x))
    (U (link (a.i (n+1)) (a.i n) x) (link (a.i (n+1)) (a.i n) x)) +
  d.pack n 0 (d.priceAt p N L t n x • read p (a.i n) y)

/-- A tail step is charged only the local debit, irrespective of how
large the auxiliary field has become during the active batch. -/
structure Advance : Prop where
  physical : ∀ x, size p x ≤ (n:ℝ)+2 →
    size p (V x x - d.proposal p N L t y n U x) ≤ r.β n - r.β (n+1)
  auxiliary : ∀ x z, size p (w.G (n+1) (V x x - V z z)) ≤
    size p (w.G (n+1) (d.proposal p N L t y n U x - d.proposal p N L t y n U z)) +
      (r.β n - r.β (n+1)) * size p (w.G (n+1) (x-z))
  tail : N+L ≤ n → ∀ M, 0 ≤ M → Aux (w.G n) U M →
    Aux (w.G (n+1)) V (M + (r.β n - r.β (n+1)))

/-- All the requirements on the fields are local to a single layer or
two consecutive layers. Ordinary turns are excluded only while writing. -/
structure Plan : Prop where
  zero : ∀ n, Allowed n (fun _ => 0)
  bound : ∀ n U, Allowed n U → ∃ M, 0 ≤ M ∧ Aux (w.G n) U M
  fit : ∀ n U, Allowed n U → ∀ A, 0 ≤ A → Aux (w.G n) U A → ∀ x,
    ∃ s c, g.Fit n (r.β n) A (U x).toLinearMap ((w.G n).conj (U x).toLinearMap) s c
  step : ∀ i, i ≠ ⊥ → ∀ y ∈ f.color p i, ∀ᶠ n in atTop, ∀ N L, N ≤ n → 0 < L →
    (n < N+L → n ∉ Set.range Round.ordinary) →
    ∀ (t : ∀ j, Traces (r.cuts p) i j) U, Allowed n U →
      ∃ V, Allowed (n+1) V ∧ d.Advance p N L t y n U V

#check @proposal
#check @Advance
#check @Plan
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
