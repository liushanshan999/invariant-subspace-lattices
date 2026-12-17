import OrbitFieldSquare

set_option autoImplicit false
noncomputable section
namespace OrbitField
variable {E R : Type*} [PseudoMetricSpace E] [NormedCommRing R] [NormedAlgebra ℝ R]

def Tiny (f : E → R) (ε : ℝ) : Prop :=
  (∀ x, ‖f x‖ ≤ ε) ∧ ∀ x y, ‖f x - f y‖ ≤ ε * dist x y

omit [NormedAlgebra ℝ R] in
theorem Tiny.add {A B : E → R} {ε δ : ℝ} (a : Tiny A ε) (b : Tiny B δ) :
    Tiny (fun x => A x + B x) (ε+δ) := by
  constructor
  · exact fun x => (norm_add_le _ _).trans (add_le_add (a.1 x) (b.1 x))
  intro x y
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (a.2 x y) (b.2 x y))

theorem radius (L w : E → R) {A M W : ℝ} (hA : 0 ≤ A) (hm : 0 ≤ M) (hw : 0 ≤ W)
    (hL : ∀ x, ‖L x‖ ≤ A) (hM : ∀ x y, ‖L x-L y‖ ≤ M*dist x y)
    (hW : ∀ x y, ‖w x-w y‖ ≤ W*dist x y)
    {r₀ ε : ℝ} (h₀ : 0 < r₀) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < r₀ ∧ Tiny (fun x => L x * square r (w x)) ε := by
  let K := 1 + 4*A + 4*M + 8*A*W
  have hk : 0 < K := by unfold K; positivity
  let r := min (r₀/2) (min 1 (ε/K))
  have hr : 0 < r := by unfold r; positivity
  have cap : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have budget : r*K ≤ ε := (le_div_iff₀ hk).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  have small : r^2 ≤ r := by nlinarith
  refine ⟨r,hr,(min_le_left _ _).trans_lt (by linarith),?_,?_⟩
  · intro x
    apply (norm_mul_le _ _).trans
    apply (mul_le_mul (hL x) (square_norm hr _) (norm_nonneg _) hA).trans
    apply le_trans _ budget
    unfold K
    nlinarith only [mul_le_mul_of_nonneg_left small hA,hr,
      mul_nonneg hr.le hm,mul_nonneg (mul_nonneg hr.le hA) hw]
  intro x y
  apply (error_lip L w hr hA hL hM hW x y).trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  apply le_trans _ budget
  unfold K
  nlinarith only [mul_le_mul_of_nonneg_left small hm,hr,mul_nonneg hr.le hA]

#print axioms Tiny.add
#print axioms radius
end OrbitField
