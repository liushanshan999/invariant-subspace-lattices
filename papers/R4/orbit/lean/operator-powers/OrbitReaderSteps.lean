import OrbitReaderPrice
import OrbitHeadOutputStep
import OrbitHeadOutputSup

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy Finset
open scoped ENNReal
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (p : Scale) {i : P} {N L : ℕ}
    (t : ∀ n, Traces (r.cuts p) i n) (F : ∀ n, (X n → ℂ) → X n → ℂ) (y : Space p)
    {B : ℝ} {e : ℕ → ℝ}

theorem finite_test (h : d.Packed) (hp : p.val ≠ ∞)
    (bound : ∀ n ∈ Ico N (N+L), ‖(w.readout p).G n y‖ ≤ B * (d.slots p hp).C n)
    (test : d.ProofAt p N L t F y e) :
    d.finiteTest p hp (traceReader (d.slots p hp) N t (d.lens p N)
      (d.lens_upper p hp N)) L B e F := by
  intro n hn x z
  have val (j : ℕ) (v : Space p) : d.measured p N t j v = value
      (traceReader (d.slots p hp) N t (d.lens p N) (d.lens_upper p hp N)) j v :=
    d.sample_value p hp N t j v
  have q := d.paid p t F y h (B := B) (by simpa only [factor,dif_neg hp] using bound)
    test n hn x z
  simp only [factor,dif_neg hp,copiesAt,d.pack_sub,d.packed_mix p h hp,val] at q
  exact q

theorem max_test (h : d.Packed) (hp : p.val = ∞)
    (b : SupBatch (w.readout p) N L) (hu : ∀ n, b.u n = (d.slot p n).toLinearMap)
    (bound : ∀ n ∈ Ico N (N+L), ‖(w.readout p).G n y‖ ≤ B)
    (test : d.ProofAt p N L t F y e) :
    d.supTest p (b.traced t) B e F := by
  intro n hn x z
  have val (j : ℕ) (v : Space p) : d.measured p N t j v = (b.traced t).value j v :=
    d.sample_sup p hp N t b hu j v
  have q := d.paid p t F y h (B := B) (by simpa only [factor,dif_pos hp,mul_one] using bound)
    test n hn x z
  simp only [factor,dif_pos hp,div_one,copiesAt,d.pack_sub,val] at q
  have mx (u v : X n → ℂ) : size p (w.G (n+1) (d.pack n u v)) ≤
      max (d.t n * size p (w.G n u)) (size p (w.G n v)) := by
    rw [show p = supScale from Subtype.ext hp]
    exact d.packed_max h n u v
  exact q.trans (add_le_add (add_le_add (mx _ _) le_rfl) le_rfl)

theorem finite_ball (hp : p.val ≠ ∞) (test : d.ProofAt p N L t F y e) :
    d.ballTest p N F y e (fun n x => payment N L (fun j =>
      value (traceReader (d.slots p hp) N t (d.lens p N) (d.lens_upper p hp N)) j x) n) := by
  have eq : d.measured p N t =
      value (traceReader (d.slots p hp) N t (d.lens p N) (d.lens_upper p hp N)) :=
    funext fun j => funext (d.sample_value p hp N t j)
  rw [← eq]
  exact d.ball_test p N L t F y test

theorem max_ball (hp : p.val = ∞) (b : SupBatch (w.readout p) N L)
    (hu : ∀ n, b.u n = (d.slot p n).toLinearMap) (test : d.ProofAt p N L t F y e) :
    d.ballTest p N F y e (fun n x => payment N L (fun j => (b.traced t).value j x) n) := by
  have eq : d.measured p N t = (b.traced t).value :=
    funext fun j => funext (d.sample_sup p hp N t b hu j)
  rw [← eq]
  exact d.ball_test p N L t F y test

#print axioms finite_test
#print axioms max_test
#print axioms finite_ball
#print axioms max_ball
#check @finite_test
#check @max_test
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
