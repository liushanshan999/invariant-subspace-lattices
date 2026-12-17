import OrbitCyclic
import Mathlib.Analysis.Normed.Algebra.Spectrum

set_option autoImplicit false
noncomputable section
namespace OrbitField
open Polynomial
variable {E A V : Type*} [PseudoMetricSpace E] [NormedRing A]
    [NormedAlgebra ℂ A] [NormOneClass A] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : A) (z : ℕ → E → ℂ) {d k B N : ℕ}

omit [NormOneClass A] [PseudoMetricSpace E] in
theorem read_prefix (F : Cyclic T →L[ℂ] V)
    (kill : ∀ u, F (gen T ^ (k+1) * u) = 0) (hk : k < d) (x : E) :
    F (pre (gen T) z d x) = F (pre (gen T) z (k+1) x) := by
  have eq : d = (k+1) + (d-(k+1)) := by omega
  conv_lhs => rw [eq,pre_split,map_add,kill,add_zero]

theorem read_interpolation (y : ℕ → E → ℂ) (F : Cyclic T →L[ℂ] V)
    (nil : T^d = 0) (hk : k < d) (kill : ∀ u, F (gen T ^ (k+1) * u) = 0)
    (hz : ∀ j < d, Regular (z j)) (hy : ∀ j < d, Regular (y j)) (hn : B + 2*k ≤ N)
    {τ ε : ℝ} (ht : 0 < τ) (he : 0 < ε)
    (sep : ∀ x, (∃ i < d, y i x ≠ 0) → τ ≤ ‖F (pre (gen T) z d x)‖) :
    ∃ U : E → Cyclic T, Regular U ∧ (∀ x, (∀ i < d, y i x = 0) → U x = 0) ∧
      (∀ x, ∃ p : ℂ[X], (↑(U x) : A) = aeval T (X^B * p)) ∧
      Tiny (fun x => gen T ^ N * pre (gen T) y d x - U x * pre (gen T) z d x) ε := by
  apply coefficient_interpolation T z y nil hk hz hy hn (show 0 < τ/(1+‖F‖) by positivity) he
  intro x hx
  have h := sep x hx
  rw [read_prefix T z F kill hk x] at h
  apply (div_le_iff₀' (by positivity : 0 < 1+‖F‖)).mpr
  exact (h.trans (F.le_opNorm _)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

#print axioms read_prefix
#print axioms read_interpolation
#check @read_interpolation
end OrbitField
