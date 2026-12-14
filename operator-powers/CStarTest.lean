import CStarStrict

set_option autoImplicit false
noncomputable section
namespace Recut
open Filter Topology
variable {A B I : Type*} [CStarAlgebra A] [CStarAlgebra B]

def test (x c : A) (k : ℕ) (r : ℝ) := r⁻¹ • (x^k-c)
def square (x : A) := star x * x

theorem square_norm (x : A) : ‖square x‖ = ‖x‖^2 := by
  rw [square,CStarRing.norm_star_mul_self,sq]

theorem test_lt (x c : A) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ‖square (test x c k r)‖ < 1 ↔ ‖x^k-c‖ < r := by
  rw [square_norm,sq_lt_one_iff₀ (norm_nonneg _),test,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_lt_iff₀ hr,mul_one]

theorem map_test (π : A →⋆ₐ[ℂ] B) (x c : A) (k : ℕ) (r : ℝ) :
    π (square (test x c k r)) = square (test (π x) (π c) k r) := by
  have a : π (test x c k r) = r⁻¹ • π (x^k-c) := π.toAlgHom.map_smul_of_tower _ _
  rw [square,map_mul,map_star,a,map_sub,map_pow]
  rfl

theorem square_gap (a b : A) (hb : ‖b‖ ≤ 1) {t : ℝ} (h : ‖a-b‖ ≤ t) :
    ‖square a - square b‖ ≤ t*(2+t) := by
  have ht := (norm_nonneg _).trans h
  have ha : ‖a‖ ≤ t+1 := (norm_le_norm_sub_add _ b).trans (add_le_add h hb)
  rw [show square a - square b = star (a-b)*a+star b*(a-b) by
    rw [square,square,star_sub,sub_mul,mul_sub]; abel]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
  rw [norm_star,norm_star]
  exact (add_le_add (mul_le_mul h ha (norm_nonneg _) ht)
    (mul_le_mul hb h (norm_nonneg _) zero_le_one)).trans (le_of_eq (by ring))

variable [Nontrivial A]

theorem test_gap {x y : A} (c : A) (k : ℕ) {r R : ℝ} (hr : 0 < r)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (valid : ‖x^k-c‖ < r) :
    let t := r⁻¹ * (cost R k * dist y x)
    ‖square (test y c k r) - square (test x c k r)‖ ≤ t * (2+t) := by
  apply square_gap
  · rw [test,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_le_iff₀ hr,mul_one]
    exact valid.le
  rw [test,test,← smul_sub, sub_sub_sub_cancel_right,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  exact mul_le_mul_of_nonneg_left (power_gap y x hy hx k) (inv_nonneg.mpr hr.le)

#print axioms square_norm
#print axioms test_lt
#print axioms map_test
#print axioms square_gap
#print axioms test_gap
end Recut
