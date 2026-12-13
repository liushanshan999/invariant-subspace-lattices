import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- The metric obstruction used in the two-term example.  No special lifting
   or operator-algebra theorem is imported as an axiom.  In particular the
   nonexistence of a Lipschitz lift is a hypothesis, not a formalized citation. -/
noncomputable section
namespace OlsenPairs
open Filter Topology
open scoped NNReal

variable {X Q B : Type*} [MetricSpace X] [MetricSpace Q] [MetricSpace B]
  [CompleteSpace B]

theorem limit_of_approximate_pairs (π : B → Q) (hπ : Continuous π)
    (J : X → Q) (hJ : Isometry J) (u : ℕ → Q) (v : ℕ → B)
    (hv : ∀ i, π (v i) = u i) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (s : X → ℕ → ℕ)
    (hsidx : ∀ x, Tendsto (s x) atTop atTop)
    (hs : ∀ x, Tendsto (fun k => u (s x k)) atTop (𝓝 (J x)))
    (C : ℝ≥0)
    (hp : ∀ x y k l, dist (v (s x k)) (v (s y l)) ≤
      C * (dist (u (s x k)) (u (s y l)) + ε (s x k) + ε (s y l))) :
    ∃ L : X → B, LipschitzWith C L ∧ ∀ x, π (L x) = J x := by
  have heidx (x : X) : Tendsto (fun k => ε (s x k)) atTop (𝓝 0) :=
    hε.comp (hsidx x)
  have hcv (x : X) : CauchySeq (fun k => v (s x k)) := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have h0 := ((tendsto_iff_dist_tendsto_zero.mp (hs x)).add (heidx x)).const_mul (C : ℝ)
    simp only [add_zero, mul_zero] at h0
    obtain ⟨n, hn⟩ := eventually_atTop.1
      ((tendsto_order.mp h0).2 (δ/2) (by positivity))
    refine ⟨n, fun k hk l hl => ?_⟩
    have hu := dist_triangle (u (s x k)) (J x) (u (s x l))
    have hu' : dist (u (s x k)) (u (s x l)) ≤
        dist (u (s x k)) (J x) + dist (u (s x l)) (J x) := by
      simpa only [dist_comm (J x)] using hu
    have hv := hp x x k l
    have hk' := hn k hk
    have hl' := hn l hl
    have hle : dist (u (s x k)) (u (s x l)) + ε (s x k) + ε (s x l) ≤
        (dist (u (s x k)) (J x) + ε (s x k)) +
          (dist (u (s x l)) (J x) + ε (s x l)) := by
      linarith
    have hc : 0 ≤ (C : ℝ) := C.coe_nonneg
    calc
      dist (v (s x k)) (v (s x l))
          ≤ (C : ℝ) * (dist (u (s x k)) (u (s x l)) +
              ε (s x k) + ε (s x l)) := hv
      _ ≤ (C : ℝ) * ((dist (u (s x k)) (J x) + ε (s x k)) +
              (dist (u (s x l)) (J x) + ε (s x l))) :=
          mul_le_mul_of_nonneg_left hle hc
      _ < δ := by linarith only [hk', hl']
  choose L hL using fun x => cauchySeq_tendsto_of_complete (hcv x)
  refine ⟨L, LipschitzWith.of_dist_le_mul ?_, ?_⟩
  · intro x y
    have hU := (hs x).dist (hs y)
    have hR := ((hU.add (heidx x)).add (heidx y)).const_mul (C : ℝ)
    have h := le_of_tendsto_of_tendsto ((hL x).dist (hL y)) hR
      (Eventually.of_forall fun k => hp x y k k)
    simpa [hJ.dist_eq] using h
  · intro x
    have h := (hπ.tendsto (L x)).comp (hL x)
    exact tendsto_nhds_unique h (by simpa only [Function.comp_def, hv] using hs x)

theorem unbounded_pairs (π : B → Q) (hπ : Continuous π) (J : X → Q)
    (hJ : Isometry J) (u : ℕ → Q) (v : ℕ → B)
    (hv : ∀ i, π (v i) = u i) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0))
    (hnn : ∀ n, 0 ≤ ε n)
    (dense : ∀ N : ℕ, ∀ x : X, ∃ s : ℕ → ℕ, (∀ k, N ≤ s k) ∧
      Tendsto s atTop atTop ∧ Tendsto (fun k => u (s k)) atTop (𝓝 (J x)))
    (N : ℕ) (C : ℝ≥0)
    (obstruction : ¬ ∃ L : X → B, LipschitzWith C L ∧ ∀ x, π (L x) = J x) :
    ∃ m n : ℕ, N ≤ m ∧ m < n ∧
      C * (dist (u m) (u n) + ε m + ε n) < dist (v m) (v n) := by
  by_contra! h
  choose s hN hsidx hs using dense N
  apply obstruction
  apply limit_of_approximate_pairs π hπ J hJ u v hv ε hε s hsidx hs C
  intro x y k l
  rcases lt_trichotomy (s x k) (s y l) with hlt | heq | hgt
  · exact h _ _ (hN x k) hlt
  · rw [heq, dist_self, dist_self, zero_add]
    exact mul_nonneg C.coe_nonneg (add_nonneg (hnn _) (hnn _))
  · rw [dist_comm (v _), dist_comm (u _), add_right_comm]
    exact h _ _ (hN y l) hgt

#print axioms limit_of_approximate_pairs
#print axioms unbounded_pairs
end OlsenPairs
