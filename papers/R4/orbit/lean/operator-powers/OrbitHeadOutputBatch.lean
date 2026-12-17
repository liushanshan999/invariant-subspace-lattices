import OrbitHeadOutput

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy
open scoped ENNReal
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (p : Scale) {N L : ℕ}

theorem finite_batch (hp : p.val ≠ ∞) {b : ℝ} (hb : 0 < b)
    (mass : 1 ≤ L * b ^ p.val.toReal ∧ L * b ^ p.val.toReal ≤ 2)
    (fixed : ∀ n, N ≤ n → n < N+L → d.t n = b)
    (spent : ∀ n, N ≤ n → n < N+L → r.β N - r.β n ≤ b) :
    Batch (d.slots p hp) N L b := by
  refine ⟨hb,mass,fixed,spent,?_⟩
  intro x
  change ‖changeAt p (a.i N) (w.G N) (put p (a.i N) (read p (a.i N) x))‖ ≤ _
  rw [change_put,put_norm]
  exact change_size _ _ _ _

def supBatch (hL : 0 < L) (fixed : ∀ n, N ≤ n → n < N+L → d.t n = 1)
    {i : P} (t : ∀ n, Traces (r.cuts p) i n) : SupBatch (w.readout p) N L where
  length := hL
  a := d.t
  u n := (d.slot p n).toLinearMap
  pos n := (d.pos n).le
  fixed := fixed
  split n _ x := by
    refine max_le ?_ (w.restrict p n x)
    change d.t n * ‖changeAt p (a.i n) (w.G n) (d.slot p n x)‖ ≤ _
    rw [← d.aux_size]
    exact read_le _ _ _
  range n _ _ := d.slot_range p n
  J n := (t n).J
  nonempty n := (t n).nonempty

theorem tail (x : Space p) (n : ℕ) (hn : N ≤ n) :
    d.t n * ‖(w.readout p).G n
      (d.slot p n ((r.cuts p).p (n+1) x) - (r.cuts p).p n x)‖ ≤
      ‖x - (r.cuts p).p N x‖ := by
  change d.t n * ‖changeAt p (a.i n) (w.G n)
    (d.slot p n (cut p (a.i (n+1)) x) - cut p (a.i n) x)‖ ≤ ‖x - cut p (a.i N) x‖
  have hz : read p (d.j n) (cut p (a.i N) x) = 0 := by
    funext k
    exact cut_off p (a.i N) x (fun h => d.fresh n k (a.nested hn h))
  rw [← d.phys_size]
  simpa only [map_sub,hz,sub_zero] using read_le p (d.j n) (x - cut p (a.i N) x)

#print axioms finite_batch
#print axioms tail
#check @supBatch
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
