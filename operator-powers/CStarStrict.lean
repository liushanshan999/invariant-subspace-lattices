import CStarStable

set_option autoImplicit false
noncomputable section
namespace Recut
open Filter Topology
variable {A B I : Type*} [CStarAlgebra A] [CStarAlgebra B] {l : Filter I}
  {π : A →⋆ₐ[ℂ] B} {x z : A} {y w : I → A}

theorem StrictLeft.mul (hy : StrictLeft π l y x) (hw : StrictLeft π l w z)
    {R : ℝ} (h : ∀ᶠ i in l, ‖w i‖ ≤ R) :
    StrictLeft π l (fun i => y i * w i) (x*z) := by
  intro j hj
  have a := (hy j hj).zero_mul_isBoundedUnder_le (g := w) ⟨R,h⟩
  have b := hw (j*x) (by rw [map_mul,hj,zero_mul])
  have c := a.add b
  rw [zero_add] at c
  apply c.congr'
  exact Eventually.of_forall fun i => by
    simp only [mul_sub,sub_mul,mul_assoc]
    abel

theorem StrictLeft.pow (hy : StrictLeft π l y x) {R : ℝ} (h : ∀ᶠ i in l, ‖y i‖ ≤ R) (n : ℕ) :
    StrictLeft π l (fun i => y i ^ n) (x^n) := by
  induction n with
  | zero => intro j _; simp; exact tendsto_const_nhds
  | succ n ih => simp only [pow_succ]; exact ih.mul hy h

theorem StrictLeft.sub_const (hy : StrictLeft π l y x) (a : A) :
    StrictLeft π l (fun i => y i - a) (x-a) := by
  intro j hj
  simpa only [sub_sub_sub_cancel_right] using hy j hj

theorem StrictLeft.smul (hy : StrictLeft π l y x) (r : ℝ) :
    StrictLeft π l (fun i => r • y i) (r • x) := by
  intro j hj
  simp only [← smul_sub,mul_smul_comm]
  simpa only [smul_zero] using (hy j hj).const_smul r

theorem StrictLeft.add_zero {d : I → A} (hd : StrictLeft π l d 0) (a : A) :
    StrictLeft π l (fun i => a + d i) a := by
  intro j hj
  simpa only [add_sub_cancel_left,sub_zero] using hd j hj

#print axioms StrictLeft.mul
#print axioms StrictLeft.pow
#print axioms StrictLeft.sub_const
#print axioms StrictLeft.smul
#print axioms StrictLeft.add_zero
end Recut
