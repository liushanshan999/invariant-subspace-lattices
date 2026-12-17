import CStarCut
import CStarWeight
import CStarUnit
import Mathlib.Topology.MetricSpace.HausdorffDistance

set_option autoImplicit false
noncomputable section
namespace CStarRamp
open scoped CStarAlgebra

/-- A nilpotent within any prescribed strict upper bound for the spectral radius. -/
theorem unital_approx {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Nontrivial A] (a : A) (r : ℝ) (hr : spectralRadius ℂ a < ENNReal.ofReal r) :
    ∃ z : A, IsNilpotent z ∧ ‖a-z‖ < r := by
  obtain ⟨s, hs, hsr⟩ := exists_between (ENNReal.toReal_lt_of_lt_ofReal hr)
  have sp : 0 < s := ENNReal.toReal_nonneg.trans_lt hs
  obtain ⟨y, hy, hwt⟩ := weight a s sp ((ENNReal.lt_ofReal_iff_toReal_lt hr.ne_top).mpr hs)
  let d := r/s - 1
  have hq : 1 < r/s := (one_lt_div sp).mpr hsr
  have hd : 0 < d := sub_pos.mpr hq
  obtain ⟨n, hn⟩ := exists_nat_gt (‖y‖/d)
  obtain ⟨hN, hdist⟩ := finite_cut a y hy sp.le hd hwt n ((div_lt_iff₀ hd).mp hn).le
  refine ⟨_, ⟨_, hN⟩, hdist.trans_lt ((lt_div_iff₀ sp).mp ?_)⟩
  apply (Real.sqrt_lt' (zero_lt_one.trans hq)).mpr
  unfold d
  nlinarith [sq_nonneg (r/s - 1)]

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- The general case, using the spectrum in the forced unitization. -/
theorem approximation (a : A) (r : ℝ) (hr : spectralRadius ℂ (a : A⁺¹) < ENNReal.ofReal r) :
    ∃ b : A, (∃ n : ℕ, positivePower b n = 0) ∧ ‖a-b‖ < r := by
  refine from_unitization ?_ a r hr
  intro u v w
  exact @unital_approx (A⁺¹) _ u v w

/-- The distance estimate, including the spectral radius zero case. -/
theorem distance_nilpotents (a : A) :
    Metric.infDist a {b : A | ∃ n : ℕ, positivePower b n = 0} ≤
      (spectralRadius ℂ (a : A⁺¹)).toReal := by
  by_contra! h
  have ht : spectralRadius ℂ (a : A⁺¹) ≠ ⊤ := ne_of_lt
    ((spectrum.spectralRadius_le_nnnorm (𝕜 := ℂ) (a : A⁺¹)).trans_lt ENNReal.coe_lt_top)
  obtain ⟨b, hb, hdist⟩ := approximation a _ ((ENNReal.lt_ofReal_iff_toReal_lt ht).mpr h)
  rw [← dist_eq_norm] at hdist
  exact hdist.not_ge (Metric.infDist_le_dist_of_mem hb)

theorem quasinilpotent_closure (a : A) (h : spectralRadius ℂ (a : A⁺¹) = 0) :
    a ∈ closure {b : A | ∃ n : ℕ, positivePower b n = 0} := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨b, hb, hd⟩ := approximation a ε (h.trans_lt (ENNReal.ofReal_pos.mpr hε))
  exact ⟨b, hb, by rwa [dist_eq_norm]⟩

#print axioms unital_approx
#print axioms approximation
#print axioms distance_nilpotents
#print axioms quasinilpotent_closure
#check @distance_nilpotents
#check @quasinilpotent_closure
end CStarRamp
