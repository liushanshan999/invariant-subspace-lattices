import OrbitEnergySums
import OrbitBatch

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy
open Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {N m : ℕ} {d g r : ℝ}

/-- Physical output with front `u` and back `v`. The linear map `J`
inserts the fresh block, including the weight and chart. -/
def output (J : E →ₗ[ℂ] E) (u v : E) := v + J (u-v)

def copyBlock (J : ℕ → E →ₗ[ℂ] E) (u v : ℕ → E) (j : ℕ) := J j (u j - v j)

def targetBlock (J : ℕ → E →ₗ[ℂ] E) (q : ℕ → ℂ) (y : E) (j : ℕ) := J j (-(q j • y))

theorem target_norm (J G : E →ₗ[ℂ] E) (q : ℂ) (y : E) (a : ℝ)
    (h : ∀ z, ‖J z‖ ≤ a * ‖G z‖) :
    ‖J (-(q • y))‖ ≤ ‖q‖ * a * ‖G y‖ := by
  refine (h _).trans_eq ?_
  rw [map_neg,map_smul,norm_neg,norm_smul]
  ring

/-- The single physical estimate is the first line of A(17), evaluated
at the actual head. The target is added to the back port only. -/
theorem sum_control (J : ℕ → E →ₗ[ℂ] E) (u v : ℕ → E) (q : ℕ → ℂ) (y : E)
    (h : N ≤ m) (start : v N = 0) (e : ℕ → ℝ) (he : 0 ≤ e m)
    (step : ∀ j ∈ Ico N m, ‖v (j+1) - output (J j) (u j) (v j) -
      output (J j) 0 (q j • y)‖ ≤ e j - e (j+1))
    (copy : ‖∑ j ∈ Ico N m, copyBlock J u v j‖ ≤ d)
    (extra : ‖∑ j ∈ Ico N m, targetBlock J q y j‖ ≤ g)
    (miss : ‖(∑ j ∈ Ico N m, q j) - 1‖ ≤ r) :
    ‖v m - y‖ ≤ e N + (d + g + r * ‖y‖) := by
  refine sum_batch v (copyBlock J u v) (targetBlock J q y) q y N m h start e d g r ?_
    he copy extra miss
  intro j hj
  refine le_trans (le_of_eq ?_) (step j hj)
  congr 1
  rw [copyBlock,targetBlock,output,output,zero_sub]
  abel

#print axioms target_norm
#print axioms sum_control
#check @sum_control
end OrbitClosed.Energy
