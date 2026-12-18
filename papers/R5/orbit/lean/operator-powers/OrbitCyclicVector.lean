import OrbitCyclicRead

set_option autoImplicit false
noncomputable section
namespace OrbitField
open Polynomial
variable {E V W : Type*} [PseudoMetricSpace E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (T : V →L[ℂ] V) (v : V)

def onHead : Cyclic T →L[ℂ] V :=
  LinearMap.mkContinuous
    { toFun := fun u => (u : V →L[ℂ] V) v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ‖v‖ (fun u => by
      change ‖(u : V →L[ℂ] V) v‖ ≤ ‖v‖ * ‖u‖
      rw [mul_comm]
      exact (u : V →L[ℂ] V).le_opNorm _)

theorem onHead_power (u : Cyclic T) (n : ℕ) :
    onHead T v (gen T ^ n * u) = (T^n) (onHead T v u) := by
  change (↑(gen T ^ n * u) : V →L[ℂ] V) v = _
  rw [Subalgebra.coe_mul,Subalgebra.coe_pow,ContinuousLinearMap.mul_apply]
  rfl

def TinyVector (f : E → V) (ε : ℝ) : Prop :=
  (∀ x, ‖f x‖ ≤ ε) ∧ ∀ x y, ‖f x - f y‖ ≤ ε * dist x y

def expansion (z : ℕ → E → ℂ) (d : ℕ) (x : E) :=
  onHead T v (pre (gen T) z d x)

theorem vector_error {f : E → Cyclic T} {ε : ℝ} (he : 0 < ε)
    (h : Tiny f (ε / (1+‖v‖))) :
    TinyVector (fun x => onHead T v (f x)) ε := by
  have eval (u : Cyclic T) : ‖onHead T v u‖ ≤ ‖v‖ * ‖u‖ := by
    rw [mul_comm]
    exact (u : V →L[ℂ] V).le_opNorm v
  have b : ‖v‖ * (ε / (1+‖v‖)) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  constructor
  · intro x
    exact (eval _).trans
      ((mul_le_mul_of_nonneg_left (h.1 x) (norm_nonneg _)).trans b)
  intro x y
  rw [← map_sub]
  apply (eval _).trans
  apply (mul_le_mul_of_nonneg_left (h.2 x y) (norm_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right b dist_nonneg

theorem vector_interpolation [Nontrivial V] (z y : ℕ → E → ℂ) (F : V →L[ℂ] W)
    {d k B N : ℕ} (nil : T^d = 0) (hk : k < d)
    (kill : ∀ u, F ((T^(k+1)) (onHead T v u)) = 0)
    (hz : ∀ j < d, Regular (z j)) (hy : ∀ j < d, Regular (y j)) (hn : B + 2*k ≤ N)
    {τ ε : ℝ} (ht : 0 < τ) (he : 0 < ε)
    (sep : ∀ x, (∃ i < d, y i x ≠ 0) → τ ≤ ‖F (expansion T v z d x)‖) :
    ∃ U : E → Cyclic T, Regular U ∧ (∀ x, (∀ i < d, y i x = 0) → U x = 0) ∧
      (∀ x, ∃ p : ℂ[X], (↑(U x) : V →L[ℂ] V) = aeval T (X^B * p)) ∧
      TinyVector (fun x => (T^N) (expansion T v y d x) -
        (↑(U x) : V →L[ℂ] V) (expansion T v z d x)) ε := by
  have vanish (u : Cyclic T) : F.comp (onHead T v) (gen T ^ (k+1) * u) = 0 := by
    rw [ContinuousLinearMap.comp_apply,onHead_power,kill]
  obtain ⟨U,hU,off,pol,err⟩ := read_interpolation T z y (F.comp (onHead T v))
    nil hk vanish hz hy hn ht (show 0 < ε / (1+‖v‖) by positivity) sep
  refine ⟨U,hU,off,pol,?_⟩
  have e := vector_error T v he err
  simp only [map_sub,onHead_power] at e
  exact e

#print axioms onHead_power
#print axioms vector_error
#print axioms vector_interpolation
#check @vector_interpolation
end OrbitField
