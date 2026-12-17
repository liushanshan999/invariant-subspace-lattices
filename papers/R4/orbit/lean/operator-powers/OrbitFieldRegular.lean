import OrbitFieldStep

set_option autoImplicit false
noncomputable section
namespace OrbitField
variable {E R : Type*} [PseudoMetricSpace E] [NormedCommRing R]

/-- Both bounds are finite. The domain may itself be a bounded region. -/
def Regular (f : E → R) : Prop := ∃ K : ℝ, 0 ≤ K ∧ Tiny f K

theorem const (a : R) : Regular (fun _ : E => a) := by
  refine ⟨‖a‖,norm_nonneg _,fun _ => le_rfl,?_⟩
  intro x y
  rw [sub_self,norm_zero]
  positivity

variable {f g : E → R}

theorem Regular.add (hf : Regular f) (hg : Regular g) : Regular (fun x => f x + g x) := by
  obtain ⟨A,ha,a⟩ := hf
  obtain ⟨B,hb,b⟩ := hg
  exact ⟨_,add_nonneg ha hb,a.add b⟩

theorem Regular.neg (hf : Regular f) : Regular (fun x => -f x) := by
  obtain ⟨A,ha,a⟩ := hf
  refine ⟨A,ha,fun x => by simpa only [norm_neg] using a.1 x,?_⟩
  intro x y
  rw [neg_sub_neg,norm_sub_rev]
  exact a.2 x y

theorem Regular.sub (hf : Regular f) (hg : Regular g) : Regular (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Regular.mul (hf : Regular f) (hg : Regular g) : Regular (fun x => f x * g x) := by
  obtain ⟨A,ha,a⟩ := hf
  obtain ⟨B,hb,b⟩ := hg
  refine ⟨2*A*B,by positivity,?_,?_⟩
  · intro x
    exact (norm_mul_le _ _).trans ((mul_le_mul (a.1 x) (b.1 x) (norm_nonneg _) ha).trans
      (by nlinarith))
  intro x y
  rw [show f x*g x - f y*g y = (f x-f y)*g x + f y*(g x-g y) by ring]
  apply (norm_add_le _ _).trans
  have h₁ := (norm_mul_le (f x-f y) (g x)).trans
    (mul_le_mul (a.2 x y) (b.1 x) (norm_nonneg _) (by positivity))
  have h₂ := (norm_mul_le (f y) (g x-g y)).trans
    (mul_le_mul (a.1 y) (b.2 x y) (norm_nonneg _) ha)
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))

theorem Regular.pow (hf : Regular f) (n : ℕ) : Regular (fun x => (f x)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (E := E) (1:R))
  | succ n ih => simpa only [pow_succ] using ih.mul hf

variable [NormedAlgebra ℝ R]

theorem Regular.cut_mul (hf : Regular f) (hg : Regular g) {r : ℝ} (hr : 0 < r) :
    Regular (fun x => cut r (f x) • g x) := by
  obtain ⟨A,ha,a⟩ := hf
  obtain ⟨B,hb,b⟩ := hg
  refine ⟨B + A/r*B,by positivity,?_,?_⟩
  · intro x
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (cut_range r _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cut_range r _).2).trans
      ((b.1 x).trans (le_add_of_nonneg_right (by positivity)))
  intro x y
  rw [show cut r (f x) • g x - cut r (f y) • g y =
      cut r (f x) • (g x-g y) + (cut r (f x)-cut r (f y)) • g y by
        rw [smul_sub,sub_smul,sub_add_sub_cancel]]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (cut_range r _).1,add_mul]
  apply add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (cut_range r _).2).trans (b.2 x y))
  have h := (cut_lip hr (f x) (f y)).trans (div_le_div_of_nonneg_right (a.2 x y) hr.le)
  exact (mul_le_mul h (b.1 y) (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

#print axioms const
#print axioms Regular.add
#print axioms Regular.neg
#print axioms Regular.sub
#print axioms Regular.mul
#print axioms Regular.pow
#print axioms Regular.cut_mul
end OrbitField
