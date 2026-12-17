import OrbitFieldError

set_option autoImplicit false
noncomputable section
namespace OrbitField
variable {E R : Type*} [PseudoMetricSpace E] [NormedCommRing R] [NormedAlgebra ℝ R]

def patch (r : ℝ) (L v w : E → R) (x : E) :=
  cut r (w x) • (L x * (v x - w x))

def rest (r : ℝ) (H w : E → R) (x : E) :=
  H x - cut r (w x) • H x

omit [PseudoMetricSpace E] in
theorem lowering {r : ℝ} (hr : 0 < r) (H w : E → R) (x : E)
    (h : rest r H w x ≠ 0) : H x ≠ 0 ∧ r < ‖w x‖ := by
  constructor
  · intro hz
    exact h (by rw [rest,hz,smul_zero,sub_zero])
  exact lt_of_not_ge fun hw => h (by rw [rest,cut_in hr hw,one_smul,sub_self])

omit [PseudoMetricSpace E] in
theorem step_id {r : ℝ} (hr : 0 < r) (L v w H : E → R)
    (inv : ∀ x, ‖w x‖ ≤ 2*r → L x * v x ^ 2 = H x) (P : E → R) (x : E) :
    H x - (patch r L v w x + P x) * (w x + v x) =
      L x * square r (w x) + (rest r H w x - P x * (w x + v x)) := by
  by_cases small : ‖w x‖ ≤ 2*r
  · rw [patch,square,rest,add_mul,smul_mul_assoc,mul_smul_comm,
      show L x * (v x-w x) * (w x+v x) = L x * v x ^ 2 - L x * w x ^ 2 by ring,
      inv x small,smul_sub]
    ring
  rw [patch,square,rest,cut_out hr (le_of_not_ge small)]
  simp

/-- The inductive target is zero throughout the inner tube. Its error
can be added without a division by a small coordinate. -/
theorem reduce_step (L v w H : E → R)
    {A M W : ℝ} (hA : 0 ≤ A) (hm : 0 ≤ M) (hw : 0 ≤ W)
    (hL : ∀ x, ‖L x‖ ≤ A) (hM : ∀ x y, ‖L x-L y‖ ≤ M*dist x y)
    (hW : ∀ x y, ‖w x-w y‖ ≤ W*dist x y)
    {r₀ ε : ℝ} (h₀ : 0 < r₀) (he : 0 < ε)
    (inv : ∀ x, ‖w x‖ ≤ 2*r₀ → L x * v x ^ 2 = H x) :
    ∃ r : ℝ, 0 < r ∧ r < r₀ ∧
      (∀ x, rest r H w x ≠ 0 → H x ≠ 0 ∧ r < ‖w x‖) ∧
      ∀ P : E → R, Tiny (fun x => rest r H w x - P x * (w x + v x)) (ε/2) →
        Tiny (fun x => H x - (patch r L v w x + P x) * (w x + v x)) ε := by
  obtain ⟨r,hr,lt,bound⟩ := radius L w hA hm hw hL hM hW h₀ (half_pos he)
  refine ⟨r,hr,lt,lowering hr H w,?_⟩
  intro P hp
  have h := bound.add hp
  rw [add_halves] at h
  have localInv : ∀ x, ‖w x‖ ≤ 2*r → L x * v x ^ 2 = H x :=
    fun x hx => inv x (hx.trans (by linarith))
  simp only [step_id hr L v w H localInv P]
  exact h

#print axioms lowering
#print axioms step_id
#print axioms reduce_step
#check @reduce_step
end OrbitField
