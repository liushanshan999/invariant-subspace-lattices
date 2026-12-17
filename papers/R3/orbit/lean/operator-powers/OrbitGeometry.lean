import OrbitDetect
import OrbitLoss

set_option autoImplicit false
noncomputable section
namespace OrbitClosed
open Filter Topology Set
variable {P E : Type} [SemilatticeSup P] [OrderBot P] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Data independent of the choice of normalization. -/
structure Readout (c : Cuts P E) where
  A : ℕ → ℝ
  posA : ∀ n, 0 ≤ A n
  budget : Tendsto (fun n => (c.traces n).card * A n * c.b n) atTop (𝓝 0)
  decomp : ∀ n (I : Idl P) x, c.p n x -
    ∑ i ∈ (c.traces n).filter (fun i => I.val i ≠ true), c.test n i (c.p n x) ∈ c.L n I
  testBound : ∀ n i, i ∈ c.traces n → ∀ x, ‖c.test n i x‖ ≤ A n * ‖x‖
  G : ℕ → E →ₗ[ℂ] E
  inv : ∀ n, ∃ K : ℝ, 0 < K ∧ ∀ x, ‖x‖ ≤ K * ‖G n x‖
  restrict : ∀ m x, ‖G m (c.p m x)‖ ≤ ‖G (m+1) x‖
  small : ∀ m I x, ‖G m (c.r m I x)‖ ≤ (c.b m - c.b (m+1)) / 2 * ‖G (m+1) x‖

variable {c : Cuts P E}

/-- In the maximum norm no growing denominator has to be paid.
The unnormalised estimate already separates every omitted ideal. -/
theorem Readout.max_separate [CompleteSpace E] (w : Readout c) (I : Idl P) (x : E)
    (hx : x ∉ c.heads.space I) :
    ∃ i : P, I.val i ≠ true ∧ ∃ z : ℂ, ∀ᶠ m in atTop,
      ∀ J : Idl P, J.val i ≠ true → 4 ≤ gap c w.G (z • x) m J := by
  obtain ⟨i,hi,a,ha,h⟩ := c.detect w.A w.posA w.budget w.decomp w.testBound w.G w.inv
    w.restrict w.small I x hx
  let z := ((4/a : ℝ) : ℂ)
  have hz : ‖z‖ = 4/a := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hn : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; positivity)
  refine ⟨i,hi,z,?_⟩
  filter_upwards [h] with m hm
  intro J hj
  apply (gap_iff _ _ _ _ _ _).mpr
  intro y hy
  have hlow := hm J hj _ ((c.L m J).smul_mem z⁻¹ hy)
  rw [map_smul, show z • c.p m x - y = z • (c.p m x - z⁻¹ • y) by
    rw [smul_sub, smul_inv_smul₀ hn], map_smul, norm_smul, hz]
  exact (div_mul_cancel₀ 4 ha.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 4 / a))

/-- The left slot is u, the right slot is the old physical projection.
Each correction is only applied to the ideal candidate y. -/
structure Slots (w : Readout c) (p : ℝ) where
  hp : 1 ≤ p
  a : ℕ → ℝ
  pos : ∀ n, 0 < a n
  cap : ∀ n, a n ≤ 1
  u : ℕ → E →ₗ[ℂ] E
  left : ℕ → Idl P → E →ₗ[ℂ] E
  retreat : ∀ n I y, y ∈ c.L (n+1) I → u n y + left n I y ∈ c.L n I
  blocks : ∀ n z, a n ^ p * ‖w.G n (u n z)‖ ^ p + ‖w.G n (c.p n z)‖ ^ p ≤
    ‖w.G (n+1) z‖ ^ p
  correct : ∀ n I y, y ∈ c.L (n+1) I → ∀ x,
    max ‖w.G n (left n I y)‖ ‖w.G n (c.r n I y)‖ ≤
      (c.b n - c.b (n+1)) / 2 * (‖x‖ + ‖w.G (n+1) (c.p (n+1) x - y)‖)
  disjoint : ∀ x, Summable fun n =>
    (a n * ‖w.G n (u n (c.p (n+1) x) - c.p n x)‖) ^ p

namespace Slots
variable {w : Readout c} {p : ℝ} (s : Slots w p)

def C : ℕ → ℝ
  | 0 => 1
  | n+1 => C n * (1 + s.a n ^ p)^(1/p)

theorem Cstep (n : ℕ) : s.C (n+1) = s.C n * (1 + s.a n ^ p)^(1/p) := by rw [C]

theorem Cpos (n : ℕ) : 0 < s.C n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih =>
    rw [s.Cstep]
    have := s.pos n
    positivity

def D (x : E) (n : ℕ) : ℝ := s.a n * ‖w.G n (s.u n (c.p (n+1) x) - c.p n x)‖

theorem Dpos (x : E) (n : ℕ) : 0 ≤ s.D x n := mul_nonneg (s.pos n).le (norm_nonneg _)

theorem compare (x : E) (n : ℕ) (I : Idl P) (y : E) (hy : y ∈ c.L (n+1) I) :
    gap c w.G x n I / s.C n - Loss.loss p s.a s.C c.b (s.D x) ‖x‖ n ≤
      (1 + (c.b n - c.b (n+1))) * (‖w.G (n+1) (c.p (n+1) x - y)‖ / s.C (n+1)) := by
  let v := c.p (n+1) x
  have h := (gap_iff c w.G x n I _).mp le_rfl
  have hc := s.correct n I y hy x
  unfold Loss.loss
  rw [s.Cstep]
  refine Loss.lower s.hp (s.pos n) (s.cap n) (s.Cpos n) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (sub_nonneg.mpr (c.dec (Nat.le_succ n)))
    (s.blocks n (v-y)) ?_ ?_
  · apply (h _ (s.retreat n I y hy)).trans
    rw [D, mul_div_cancel_left₀ _ (s.pos n).ne',
      show c.p n x - (s.u n y + s.left n I y) =
        s.u n (v-y) - (s.u n v - c.p n x) - s.left n I y by rw [map_sub]; abel,
      map_sub, map_sub]
    exact (norm_sub_le _ _).trans
      (add_le_add (norm_sub_le _ _) ((le_max_left _ _).trans hc))
  · apply (h _ (c.retreat n I y hy)).trans
    rw [show c.p n x - (c.p n y + c.r n I y) = c.p n (v-y) - c.r n I y by
      unfold v; rw [map_sub,c.nested]; abel, map_sub]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl ((le_max_right _ _).trans hc))

def charts : Charts c where
  A := w.A
  posA := w.posA
  budget := w.budget
  decomp := w.decomp
  testBound := w.testBound
  G := w.G
  inv := w.inv
  restrict := w.restrict
  small := w.small
  C := s.C
  pos := s.Cpos
  loss x := Loss.loss p s.a s.C c.b (s.D x) ‖x‖
  nonneg x := Loss.nonneg p s.pos s.Cpos c.dec (s.Dpos x) (norm_nonneg _)
  tail x := Loss.tail p c.b (s.D x) ‖x‖
  vanish x := Loss.vanish s.hp c.vanish (s.disjoint x) ‖x‖
  cost x := Loss.cost s.hp s.pos s.Cpos s.Cstep c.dec c.pos
    (norm_nonneg _) (s.Dpos x) (s.disjoint x)
  lower := s.compare

theorem separate [CompleteSpace E] (I : Idl P) (x : E) (hx : x ∉ c.heads.space I) :
    ∃ i : P, I.val i ≠ true ∧ ∃ z : ℂ, ∀ᶠ m in atTop,
      ∀ J : Idl P, J.val i ≠ true → 4 * s.C m ≤ gap c w.G (z • x) m J :=
  s.charts.separate I x hx

end Slots
#print axioms Readout.max_separate
#print axioms Slots.Cstep
#print axioms Slots.Cpos
#print axioms Slots.Dpos
#print axioms Slots.compare
#print axioms Slots.separate
end OrbitClosed
