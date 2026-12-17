import OrbitEnergyBatch

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy
open OrbitRows.Splice.Geo Metric
variable {P E : Type} [SemilatticeSup P] [OrderBot P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {c : Cuts P E} {w : Readout c} {N L m j : ℕ} {B : ℝ}

/-- In a maximum-norm batch there is no representative norm and no
normalization. The active front block carries weight one. -/
structure SupBatch (w : Readout c) (N L : ℕ) where
  length : 0 < L
  a : ℕ → ℝ
  u : ℕ → E →ₗ[ℂ] E
  pos : ∀ j, 0 ≤ a j
  fixed : ∀ j, N ≤ j → j < N+L → a j = 1
  split : ∀ j, N ≤ j → ∀ x,
    max (a j * ‖w.G j (u j x)‖) ‖w.G j (c.p j x)‖ ≤ ‖w.G (j+1) x‖
  range : ∀ j, N ≤ j → j < N+L → ∀ x, c.p j (u j x) = u j x
  J : ℕ → Finset (Idl P)
  nonempty : ∀ j, (J j).Nonempty

namespace SupBatch
variable (b : SupBatch w N L)

def g (w : Readout c) (j : ℕ) (z : E × E) := ‖w.G j (z.1-z.2)‖

def pair (j : ℕ) (z : E × E) := (b.u j z.1,b.u j z.2)

def frame : MaxFrame (fun _ => E × E) N L where
  length := b.length
  g := g w
  u := b.pair
  v := rightPair c
  a := b.a
  pos _ _ := norm_nonneg _
  posA := b.pos
  split j h z := by
    simp only [g,pair,rightPair,← map_sub]
    exact b.split j h (z.1-z.2)

def value (j : ℕ) (x : E) :=
  minGap (b.J j) (b.nonempty j) (fun I y => w.G N (c.prod N j I y))
    (fun I => w.G N '' (c.L N I : Set E)) (b.u j x)

def diff (j : ℕ) (z : E × E) := |b.value j z.1 - b.value j z.2|

theorem change (h : N ≤ j) (hl : j < N+L) (z : E × E) :
    b.diff j z ≤ 2 * g w (j+1) z := by
  unfold diff value
  apply min_change
  intro I _
  have h1 := c.chart_bound w.G w.restrict w.small N j I h (b.u j (z.1-z.2))
  rw [b.range j h hl] at h1
  have hcap : 1 + (c.b N - c.b j) ≤ 2 := by
    linarith only [c.dec (Nat.zero_le N),c.cap,c.pos j]
  have hleft := (max_le_iff.mp (b.split j h (z.1-z.2))).1
  rw [b.fixed j h hl,one_mul] at hleft
  rw [dist_eq_norm,← map_sub,← map_sub,← map_sub]
  exact h1.trans (mul_le_mul hcap hleft (norm_nonneg _) (by norm_num))

def gain (j : ℕ) (z : E × E) := |fire (b.value j z.1) - fire (b.value j z.2)|

def variation (w : Readout c) (f : ℕ → E → E) (j : ℕ) (z : E × E) :=
  g w j (f j z.1,f j z.2)

/-- The maximum-norm analogue of the finite-p batch estimate. -/
theorem batch_lipschitz (f : ℕ → E → E) (err : ℕ → ℝ) (hb : 0 ≤ B)
    (dec : Antitone err) (cap : err N ≤ 1) (low : ∀ j, 0 ≤ err j)
    (base : ∀ y, f N y = 0)
    (step : ∀ j, N ≤ j → ∀ z : E × E,
      variation w f (j+1) z ≤
        max (b.a j * variation w f j (b.pair j z)) (variation w f j (rightPair c j z)) +
        (if j < N+L then (B / L) * b.gain j z else 0) +
        (err j - err (j+1)) * g w (j+1) z)
    (h : N ≤ m) (x y : E) :
    ‖w.G m (f m x - f m y)‖ ≤ (4 * B + 1) * ‖w.G m (x-y)‖ := by
  have hbase (z : E × E) : variation w f N z = 0 := by simp [variation,g,base]
  refine b.frame.uniform (variation w f) err h (x,y) hb dec cap low hbase b.diff
    (fun j hj hl z => b.change hj hl z) ?_
  intro j hj z
  refine (step j hj z).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  split
  · exact (mul_le_mul_of_nonneg_left (fire_lip (b.value j z.1) (b.value j z.2))
      (by positivity : 0 ≤ B / L)).trans_eq (by unfold diff; ring)
  exact le_rfl

end SupBatch
#print axioms SupBatch.change
#print axioms SupBatch.batch_lipschitz
#check @SupBatch.batch_lipschitz
end OrbitClosed.Energy
