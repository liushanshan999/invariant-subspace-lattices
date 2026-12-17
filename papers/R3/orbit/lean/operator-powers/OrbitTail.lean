import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

set_option autoImplicit false

/- The two limits in the orbit construction. All estimates which still have
   to be supplied by the matrix construction appear as hypotheses. -/
noncomputable section
namespace OrbitTail
open Filter Topology

variable {E : Type} [NormedAddCommGroup E]

/-- Transfer a moving power estimate from truncations to all of `E`.
Only the selected powers, not the full sequence of iterates, need a bound. -/
theorem from_heads [NormedSpace ℂ E] (A : ℕ → E →L[ℂ] E) (U : E →L[ℂ] E)
    (P : ℕ → E → E) (C : ℝ)
    (hP : ∀ x, Tendsto (fun m => P m x) atTop (𝓝 x))
    (hC : ∀ m, ‖A m‖ ≤ C)
    (head : ∀ x, Tendsto (fun m => A m (P m x) - U (P m x)) atTop (𝓝 0))
    (x : E) : Tendsto (fun m => A m x) atTop (𝓝 (U x)) := by
  have ht : Tendsto (fun m => A m (x - P m x)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun m => ((A m).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC m) (norm_nonneg _)))
    simpa using ((tendsto_const_nhds (x := x)).sub (hP x)).norm.const_mul C
  have h := (ht.add (head x)).add ((U.continuous.tendsto x).comp (hP x))
  simpa only [Function.comp_def, map_sub, sub_add_sub_cancel, sub_add_cancel,
    zero_add] using h

/-- The bound `B r` is local to one batch. No bound on its growth in `r`
and no convergence of the fields `f r m` in `m` are required. -/
theorem two_limits (S : Set E) (b x : E) (P : ℕ → E → E)
    (f : ℕ → ℕ → E) (e B D : ℕ → ℝ)
    (hP : Tendsto (fun m => P m x) atTop (𝓝 x))
    (he : Tendsto e atTop (𝓝 0)) (hD : Tendsto D atTop (𝓝 0))
    (hit : ∀ᶠ r in atTop, ∀ᶠ m in atTop, ∃ y ∈ S,
      ‖y - f r m‖ ≤ 2 * e m * ‖x‖ + max (B r) (2 * e m) * ‖x - P m x‖)
    (write : ∀ᶠ r in atTop, ∀ᶠ m in atTop, ‖f r m - b‖ ≤ D r) :
    b ∈ closure S := by
  have hne : S.Nonempty := by
    obtain ⟨_,hr⟩ := hit.exists
    obtain ⟨_,_,hy,_⟩ := hr.exists
    exact ⟨_,hy⟩
  rw [Metric.mem_closure_iff_infDist_zero hne]
  apply le_antisymm _ Metric.infDist_nonneg
  apply ge_of_tendsto hD
  filter_upwards [hit, write] with r hhit hw
  have hlim : Tendsto (fun m => 2 * e m * ‖x‖ +
      max (B r) (2 * e m) * ‖x - P m x‖ + D r) atTop (𝓝 (D r)) := by
    have h₂ := he.const_mul 2
    have h₃ := ((tendsto_const_nhds (x := x)).sub hP).norm
    simpa using (((h₂.mul_const ‖x‖).add
      (((tendsto_const_nhds (x := B r)).max h₂).mul h₃)).add_const (D r))
  apply ge_of_tendsto hlim
  filter_upwards [hhit, hw] with m hm hm'
  obtain ⟨y,hy,he'⟩ := hm
  refine (Metric.infDist_le_dist_of_mem hy).trans ?_
  rw [dist_comm]
  refine (dist_triangle y (f r m) b).trans ?_
  simp only [dist_eq_norm]
  exact add_le_add he' hm'

#print axioms from_heads
#print axioms two_limits
end OrbitTail
