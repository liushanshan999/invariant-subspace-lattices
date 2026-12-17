import OrbitReaderSteps
import OrbitHeadOutputRounds

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy Finset
open scoped ENNReal
variable {X J Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)]
    {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (g : a.Copies Z) (p : Scale) {m N L : ℕ} {i : P}
    {A α : ℝ} {err e : ℕ → ℝ} {F : ∀ n, (X n → ℂ) → (X n → ℂ)}

theorem read_finite (h : d.Packed) (hp : p.val ≠ ∞) (hm : m ≤ N) (v : X m → ℂ)
    (batch : Batch (d.slots p hp) N L α) (t : ∀ n, Traces (r.cuts p) i n)
    (dec : Antitone err) (base : ∀ x, F N x = 0)
    (test : d.ProofAt p N L t F (put p (a.i m) v) err) (fit : g.FieldFit p F e A) :
    Nonempty (Energy.Round (d.slots p hp) (a.tower p).sections i (put p (a.i m) v)
      N L α (Fintype.card (X m) * ‖w.G m v‖) A err e (Space p)) := by
  have bound (n) (hn : n ∈ Ico N (N+L)) :=
    d.target_finite p h hp (hm.trans (mem_Ico.mp hn).1) v
  exact d.finite_round g p hp (target_cut p hm v) batch t (d.lens p N)
    (d.lens_lower p hp N) (d.lens_upper p hp N) dec base bound
    (d.finite_test p t F _ h hp bound test) (d.finite_ball p t F _ hp test) fit

theorem read_sup (h : d.Packed) (hm : m ≤ N) (v : X m → ℂ)
    (hL : 0 < L) (fixed : ∀ n, N ≤ n → n < N+L → d.t n = 1)
    (t : ∀ n, Traces (r.cuts supScale) i n)
    (dec : Antitone err) (base : ∀ x, F N x = 0)
    (test : d.ProofAt supScale N L t F (put supScale (a.i m) v) err)
    (fit : g.FieldFit supScale F e A) :
    Nonempty (SupRound (w.readout supScale) (a.tower supScale).sections i
      (put supScale (a.i m) v) N L (Fintype.card (X m) * ‖w.G m v‖) A err e) := by
  let b := d.supBatch supScale hL fixed t
  have bound (n) (hn : n ∈ Ico N (N+L)) :=
    d.target_sup supScale h rfl (hm.trans (mem_Ico.mp hn).1) v
  exact d.sup_round g (target_cut supScale hm v) hL fixed t dec base bound
    (d.max_test supScale t F _ h rfl b (fun _ => rfl) bound test)
    (d.max_ball supScale t F _ rfl b (fun _ => rfl) test) fit

#print axioms read_finite
#print axioms read_sup
#check @read_finite
#check @read_sup
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
