import OrbitReaderSignal
import OrbitEnergySupMiss

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy
open scoped ENNReal
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (p : Scale) {i : P}

theorem sample_value (hp : p.val ≠ ∞) (N : ℕ) (t : ∀ j, Traces (r.cuts p) i j)
    (j : ℕ) (x : Space p) :
    d.sample p N (t j) (d.U j (read p (a.i (j+1)) x)) =
      value (traceReader (d.slots p hp) N t (d.lens p N) (d.lens_upper p hp N)) j x := rfl

theorem sample_sup (hp : p.val = ∞) (N : ℕ) (t : ∀ j, Traces (r.cuts p) i j)
    {L : ℕ} (b : SupBatch (w.readout p) N L)
    (eq : ∀ j, b.u j = (d.slot p j).toLinearMap) (j : ℕ) (x : Space p) :
    d.sample p N (t j) (d.U j (read p (a.i (j+1)) x)) =
      (b.traced t).value j x := by
  unfold sample SupBatch.value SupBatch.traced
  dsimp only
  rw [d.lens_sup p hp N,eq]
  rfl

#print axioms sample_value
#print axioms sample_sup
#check @sample_value
#check @sample_sup
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
