import OrbitHeadOutputBall
import OrbitHeadOutputBatch
import OrbitHeadOutputBlocks
import OrbitHeadOutputFit
import OrbitHeadOutputStep
import OrbitHeadOutputSup

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy Finset
open scoped ENNReal
variable {X J Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)]
    {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (g : a.Copies Z) (p : Scale) {N L : ℕ} {i : P}
    {B A α : ℝ} {err e : ℕ → ℝ} {F : ∀ n, (X n → ℂ) → (X n → ℂ)}

theorem finite_round (hp : p.val ≠ ∞) {W : Type} [PseudoMetricSpace W]
    {y : Space p} (hy : cut p (a.i N) y = y)
    (batch : Batch (d.slots p hp) N L α) (t : ∀ n, Traces (r.cuts p) i n)
    (H : Space p → W)
    (lower : ∀ x z, (r.cuts p).p N x = x → (r.cuts p).p N z = z →
      ‖(w.readout p).G N (x-z)‖ / (d.slots p hp).C N ≤ 2 * dist (H x) (H z))
    (upper : ∀ x z, (r.cuts p).p N x = x → (r.cuts p).p N z = z →
      dist (H x) (H z) ≤ 2 * (‖(w.readout p).G N (x-z)‖ / (d.slots p hp).C N))
    (dec : Antitone err) (base : ∀ v, F N v = 0)
    (target : ∀ j ∈ Ico N (N+L), ‖(w.readout p).G j y‖ ≤ B * (d.slots p hp).C j)
    (step : d.finiteTest p hp (traceReader (d.slots p hp) N t H upper) L B err F)
    (raw : d.ballTest p N F y err (fun j z =>
      payment N L (fun k => value (traceReader (d.slots p hp) N t H upper) k z) j))
    (fit : g.FieldFit p F e A) :
    Nonempty (Energy.Round (d.slots p hp) (a.tower p).sections i y N L α B A err e W) := by
  exact ⟨⟨batch,t,H,lower,upper,a.extendField p F,a.field_zero p F base,target,
    d.insertAt p,fun j _ => d.insert p j,fun m _ z => (d.finite_disjoint p hp N m z).le,
    d.finite_step p hp _ dec step,d.ball p hy raw,g.field_lift p F e A fit⟩⟩

theorem sup_round {y : Space supScale} (hy : cut supScale (a.i N) y = y)
    (hL : 0 < L) (fixed : ∀ n, N ≤ n → n < N+L → d.t n = 1)
    (t : ∀ n, Traces (r.cuts supScale) i n)
    (dec : Antitone err) (base : ∀ v, F N v = 0)
    (target : ∀ j ∈ Ico N (N+L), ‖(w.readout supScale).G j y‖ ≤ B)
    (step : d.supTest supScale (d.supBatch supScale hL fixed t) B err F)
    (raw : d.ballTest supScale N F y err (fun j z =>
      payment N L (fun k => (d.supBatch supScale hL fixed t).value k z) j))
    (fit : g.FieldFit supScale F e A) :
    Nonempty (SupRound (w.readout supScale) (a.tower supScale).sections i y N L B A err e) := by
  exact ⟨⟨d.supBatch supScale hL fixed t,t,d.tail supScale,
    a.extendField supScale F,a.field_zero supScale F base,target,
    d.insertAt supScale,fun j _ => d.insert supScale j,fun m _ => d.sup_disjoint N m,
    d.sup_step supScale (d.supBatch supScale hL fixed t) (fun _ => rfl) dec step,
    d.ball supScale hy raw,g.field_lift supScale F e A fit⟩⟩

#print axioms finite_round
#print axioms sup_round
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
