import OrbitReaderTarget
import OrbitHeadOutputBall

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy Finset
open scoped ENNReal
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (p : Scale) {i : P} (N L : ℕ)
    (t : ∀ n, Traces (r.cuts p) i n) (F : ∀ n, (X n → ℂ) → X n → ℂ) (y : Space p)

def priceAt (n : ℕ) (x : X (n+1) → ℂ) : ℂ :=
  if n < N+L then ((fire (d.sample p N (t n) (d.U n x)) / L : ℝ) : ℂ) else 0

def copiesAt (n : ℕ) (x : X (n+1) → ℂ) :=
  d.pack n (F n (d.U n x)) (F n (link (a.i (n+1)) (a.i n) x))

def idealAt (n : ℕ) (x : X (n+1) → ℂ) :=
  d.copiesAt F n x + d.pack n 0 (d.priceAt p N L t n x • read p (a.i n) y)

/-- A single pair of finite, unnormalized estimates supplies the physical
and auxiliary recurrence, even after the last nonzero payment. -/
def ProofAt (e : ℕ → ℝ) : Prop :=
  ∀ n, N ≤ n →
    (∀ x, size p x ≤ (n:ℝ)+2 →
      size p (F (n+1) x - d.idealAt p N L t F y n x) ≤ e n - e (n+1)) ∧
    ∀ x z, size p (w.G (n+1) (F (n+1) x - F (n+1) z)) ≤
      size p (w.G (n+1) (d.idealAt p N L t F y n x - d.idealAt p N L t F y n z)) +
        (e n - e (n+1)) * size p (w.G (n+1) (x-z))

def measured (n : ℕ) (x : Space p) :=
  d.sample p N (t n) (d.U n (read p (a.i (n+1)) x))

theorem price_eq {n : ℕ} (hn : N ≤ n) (x : X (n+1) → ℂ) :
    payment N L (fun j => d.measured p N t j (put p (a.i (n+1)) x)) n =
      d.priceAt p N L t n x := by
  simp only [payment,mem_Ico,hn,true_and,measured,read_put,priceAt]

theorem price_diff (n : ℕ) (x z : X (n+1) → ℂ) (hn : n < N+L) :
    ‖d.priceAt p N L t n x - d.priceAt p N L t n z‖ =
      |fire (d.measured p N t n (put p (a.i (n+1)) x)) -
        fire (d.measured p N t n (put p (a.i (n+1)) z))| / L := by
  rw [priceAt,priceAt,if_pos hn,if_pos hn,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg L : 0 ≤ (L : ℝ)),
    measured,measured,read_put,read_put]

theorem ball_test {e : ℕ → ℝ} (h : d.ProofAt p N L t F y e) :
    d.ballTest p N F y e (fun n x => payment N L (fun j => d.measured p N t j x) n) := by
  intro n hn x hx
  simpa only [idealAt,copiesAt,sub_add_eq_sub_sub,d.price_eq p N L t hn] using (h n hn).1 x hx

theorem ideal_bound (n : ℕ) (x z : X (n+1) → ℂ) :
    size p (w.G (n+1) (d.idealAt p N L t F y n x - d.idealAt p N L t F y n z)) ≤
      size p (w.G (n+1) (d.copiesAt F n x - d.copiesAt F n z)) +
      size p (w.G (n+1) (d.pack n 0
        ((d.priceAt p N L t n x - d.priceAt p N L t n z) • read p (a.i n) y))) := by
  rw [idealAt,idealAt,add_sub_add_comm,d.pack_sub,sub_self,← sub_smul,map_add]
  simp only [← OrbitRows.Splice.Geo.Carry.gauge_norm,map_add]
  exact norm_add_le _ _

#print axioms price_eq
#print axioms price_diff
#print axioms ball_test
#print axioms ideal_bound
#check @ProofAt
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
