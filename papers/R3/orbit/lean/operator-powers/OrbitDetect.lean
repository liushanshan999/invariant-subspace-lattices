import OrbitCorrections
import OrbitRealize
import Mathlib.Topology.MetricSpace.HausdorffDistance

set_option autoImplicit false
noncomputable section
namespace OrbitClosed
open Filter Topology Set OrbitLimit
variable {P E : Type} [SemilatticeSup P] [OrderBot P] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Auxiliary distance to an actual finite ideal space, before normalization. -/
def gap (c : Cuts P E) (G : ℕ → E →ₗ[ℂ] E) (x : E) (n : ℕ) (I : Idl P) : ℝ :=
  Metric.infDist (G n (c.p n x)) ((G n) '' (c.L n I : Set E))

theorem gap_iff (c : Cuts P E) (G : ℕ → E →ₗ[ℂ] E) (x : E) (n : ℕ) (I : Idl P)
    (a : ℝ) : a ≤ gap c G x n I ↔ ∀ y ∈ c.L n I, a ≤ ‖G n (c.p n x - y)‖ := by
  have ne : (G n '' (c.L n I : Set E)).Nonempty := ⟨_, 0, (c.L n I).zero_mem, rfl⟩
  rw [gap, Metric.le_infDist ne]
  constructor
  · intro h y hy
    rw [map_sub, ← dist_eq_norm]
    exact h ⟨y,hy,rfl⟩
  · rintro h _ ⟨y,hy,rfl⟩
    rw [dist_eq_norm, ← map_sub]
    exact h y hy

#print axioms gap_iff

/-- Local data in the auxiliary coordinates. Only an estimate on each
individual candidate `y` is needed, not a nearest point or a positive gap. -/
structure Charts (c : Cuts P E) where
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
  C : ℕ → ℝ
  pos : ∀ n, 0 < C n
  loss : E → ℕ → ℝ
  nonneg : ∀ x m, 0 ≤ loss x m
  tail : E → ℕ → ℝ
  vanish : ∀ x, Tendsto (tail x) atTop (𝓝 0)
  cost : ∀ x n m, n ≤ m → ∑ j ∈ Finset.Ico n m, loss x j ≤ tail x n / C n
  lower : ∀ x n I, ∀ y ∈ c.L (n+1) I,
    gap c G x n I / C n - loss x n ≤
      (1 + (c.b n - c.b (n+1))) * (‖G (n+1) (c.p (n+1) x - y)‖ / C (n+1))

namespace Charts
variable {c : Cuts P E} (w : Charts c)

theorem step (x : E) (n : ℕ) (I : Idl P) :
    gap c w.G x n I / w.C n - w.loss x n ≤
      (1 + (c.b n - c.b (n+1))) * (gap c w.G x (n+1) I / w.C (n+1)) := by
  have h : 0 < 1 + (c.b n - c.b (n+1)) :=
    add_pos_of_pos_of_nonneg zero_lt_one (sub_nonneg.mpr (c.dec (Nat.le_succ n)))
  rw [← div_le_iff₀' h, le_div_iff₀ (w.pos _), gap_iff]
  intro y hy
  rw [← le_div_iff₀ (w.pos _), div_le_iff₀' h]
  exact w.lower x n I y hy

variable [CompleteSpace E]

theorem separate (I : Idl P) (x : E) (hx : x ∉ c.heads.space I) :
    ∃ i : P, I.val i ≠ true ∧ ∃ z : ℂ, ∀ᶠ m in atTop,
      ∀ J : Idl P, J.val i ≠ true → 4 * w.C m ≤ gap c w.G (z • x) m J := by
  obtain ⟨i,hi,a,ha,h⟩ := c.detect w.A w.posA w.budget w.decomp w.testBound w.G w.inv
    w.restrict w.small I x hx
  let F := {J : Idl P // J.val i ≠ true}
  let s (n : ℕ) (J : F) := gap c w.G x n J.val / w.C n
  have start : ∀ᶠ m in atTop, ∀ J : F, a / w.C m ≤ s m J := by
    filter_upwards [h] with m hm
    exact fun J => div_le_div_of_nonneg_right ((gap_iff _ _ _ _ _ _).mpr
      (hm J.val J.property)) (w.pos m).le
  obtain ⟨θ,hθ,late⟩ := c.normalized s w.C (w.loss x) (w.tail x) w.pos (w.nonneg x)
    (w.vanish x) (w.cost x) a ha start (fun m J => w.step x m J.val)
  let z := ((4/θ : ℝ) : ℂ)
  have hz : ‖z‖ = 4/θ := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hn : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; positivity)
  refine ⟨i,hi,z,?_⟩
  filter_upwards [late] with m hm
  intro J hj
  have hJ := (gap_iff _ _ _ _ _ _).mp ((le_div_iff₀ (w.pos m)).mp (hm ⟨J,hj⟩))
  apply (gap_iff _ _ _ _ _ _).mpr
  intro y hy
  have hlow := hJ _ ((c.L m J).smul_mem z⁻¹ hy)
  rw [map_smul, show z • c.p m x - y = z • (c.p m x - z⁻¹ • y) by
    rw [smul_sub, smul_inv_smul₀ hn], map_smul, norm_smul, hz]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 4 / θ))
  rw [← mul_assoc, div_mul_cancel₀ _ hθ.ne']

#print axioms step
#print axioms separate
end Charts
end OrbitClosed
