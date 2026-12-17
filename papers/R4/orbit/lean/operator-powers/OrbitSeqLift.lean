import OrbitSeqSchur
import OrbitSeqExhaust

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open Finset OrbitRows
variable (p : Scale) {X Y : Type} [Fintype X] [Fintype Y]

theorem size_smul (a : ℂ) (v : X → ℂ) : size p (a • v) = ‖a‖ * size p v :=
  norm_smul a (WithLp.toLp p.val v)

theorem size_zero : size p (0 : X → ℂ) = 0 :=
  norm_zero (E := PiLp p.val (fun _ : X => ℂ))

theorem schur [DecidableEq X] (A : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) {b : ℝ} (hb : 0 ≤ b)
    (h : Bound (coeff A) b) (v : X → ℂ) : size p (A v) ≤ b * size p v := by
  rcases hb.eq_or_lt with eq|pos
  · subst b
    have z : A v = 0 := by
      funext j
      apply norm_le_zero_iff.mp
      have hr := h.2 j
      apply (row_sum A v j).trans
      apply le_trans _ (show (∑ i, ‖coeff A i j‖) * ‖v‖ ≤ 0 from
        mul_nonpos_of_nonpos_of_nonneg hr (norm_nonneg _))
      rw [sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _)
    rw [z,size_zero,zero_mul]
  have h' : Bound (coeff ((b:ℂ)⁻¹ • A)) 1 := by
    have w := h.scale (b:ℂ)⁻¹
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg pos.le,inv_mul_cancel₀ pos.ne'] at w
    exact w
  have q := schur_one _ p h' v
  rw [LinearMap.smul_apply,size_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg pos.le] at q
  exact (inv_mul_le_iff₀ pos).mp q

theorem good_size [DecidableEq X] (T : Op X) {b : ℝ} (hb : 0 ≤ b)
    (h : Good T b) (v : X → ℂ) : size p (T v) ≤ b * size p v :=
  schur p T hb h v

def liftRect (i : X ↪ ℕ) (j : Y ↪ ℕ) (A : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) :
    Space p →L[ℂ] Space p :=
  (put p j).comp (A.toContinuousLinearMap.comp (read p i))

def lift (i : X ↪ ℕ) (T : Op X) := liftRect p i i T

theorem liftRect_norm [DecidableEq X] (i : X ↪ ℕ) (j : Y ↪ ℕ)
    (A : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) {b : ℝ} (hb : 0 ≤ b) (h : Bound (coeff A) b) :
    ‖liftRect p i j A‖ ≤ b := by
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro x
  change ‖put p j (A (read p i x))‖ ≤ _
  rw [put_norm]
  exact (schur p A hb h _).trans (mul_le_mul_of_nonneg_left (read_le p i x) hb)

theorem lift_norm [DecidableEq X] (i : X ↪ ℕ) (T : Op X) {b : ℝ} (hb : 0 ≤ b)
    (h : Good T b) : ‖lift p i T‖ ≤ b := liftRect_norm p i i T hb h

#print axioms size_smul
#print axioms size_zero
#print axioms schur
#print axioms good_size
#print axioms liftRect_norm
#print axioms lift_norm
end OrbitSeq
