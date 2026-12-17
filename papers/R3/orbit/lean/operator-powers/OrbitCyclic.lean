import OrbitFieldNilpotent
import Mathlib.RingTheory.Adjoin.Polynomial
import Mathlib.Analysis.Normed.Module.Basic

set_option autoImplicit false
noncomputable section
namespace OrbitField
open Polynomial
variable {E A : Type*} [PseudoMetricSpace E] [NormedRing A]
  [NormedAlgebra ℂ A] [NormOneClass A] (T : A)

abbrev Cyclic := Algebra.adjoin ℂ ({T} : Set A)

scoped instance cyclicRing : NormedCommRing (Cyclic T) :=
  { Subalgebra.normedRing (Cyclic T),
    Algebra.adjoinCommRingOfComm ℂ (s := ({T} : Set A))
      (by rintro a (rfl : a = T) b (rfl : b = a); rfl) with }

scoped instance cyclicUnit : NormOneClass (Cyclic T) :=
  ⟨show ‖(1:A)‖ = 1 from norm_one⟩

def gen : Cyclic T := ⟨T,Algebra.subset_adjoin rfl⟩

omit [NormOneClass A] in
theorem gen_nil {d : ℕ} (h : T^d = 0) : gen T ^ d = 0 := by
  apply Subtype.ext
  rw [Subalgebra.coe_pow]
  exact h

omit [NormOneClass A] in
theorem as_poly (b : Cyclic T) (B : ℕ) :
    ∃ p : ℂ[X], (↑(gen T ^ B * b) : A) = aeval T (X^B * p) := by
  obtain ⟨p,hp⟩ := Algebra.adjoin_eq_exists_aeval ℂ T b
  refine ⟨p,?_⟩
  rw [map_mul,map_pow,aeval_X,hp,Subalgebra.coe_mul,Subalgebra.coe_pow]
  rfl

/-- No commutativity assumption on the ambient operator algebra. The
polynomial is allowed to vary with x; its evaluation has a common bound. -/
theorem cyclic_interpolation (z : ℕ → E → ℂ) {d k B N : ℕ}
    (nil : T^d = 0) (hk : k < d)
    (hz : ∀ j < d, Regular (z j)) (hn : B + 2*k ≤ N)
    (D : E → Cyclic T) (hd : Regular D) {τ ε : ℝ} (ht : 0 < τ) (he : 0 < ε)
    (sep : ∀ x, D x ≠ 0 → τ ≤ ‖pre (gen T) z (k+1) x‖) :
    ∃ U : E → Cyclic T, Regular U ∧ (∀ x, D x = 0 → U x = 0) ∧
      (∀ x, ∃ p : ℂ[X], (↑(U x) : A) = aeval T (X^B * p)) ∧
      Tiny (fun x => gen T ^ N * D x - U x * pre (gen T) z d x) ε := by
  letI : NormedAlgebra ℝ (Cyclic T) := NormedAlgebra.restrictScalars ℝ ℂ _
  obtain ⟨P,hp,zero,e⟩ := nilpotent_interpolation (gen T) z
    (gen_nil T nil) hk hz hn D hd ht he sep
  exact ⟨fun x => gen T ^ B * P x,(const _).mul hp,fun x hx => by simp only [zero x hx,mul_zero],
    fun x => as_poly T (P x) B,e⟩

theorem coefficient_interpolation (z y : ℕ → E → ℂ) {d k B N : ℕ}
    (nil : T^d = 0) (hk : k < d)
    (hz : ∀ j < d, Regular (z j)) (hy : ∀ j < d, Regular (y j)) (hn : B + 2*k ≤ N)
    {τ ε : ℝ} (ht : 0 < τ) (he : 0 < ε)
    (sep : ∀ x, (∃ i < d, y i x ≠ 0) → τ ≤ ‖pre (gen T) z (k+1) x‖) :
    ∃ U : E → Cyclic T, Regular U ∧ (∀ x, (∀ i < d, y i x = 0) → U x = 0) ∧
      (∀ x, ∃ p : ℂ[X], (↑(U x) : A) = aeval T (X^B * p)) ∧
      Tiny (fun x => gen T ^ N * pre (gen T) y d x - U x * pre (gen T) z d x) ε := by
  have zero (x : E) (h : ∀ i < d, y i x = 0) : pre (gen T) y d x = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [h i (Finset.mem_range.mp hi),map_zero,mul_zero]
  have ok (x : E) (hx : pre (gen T) y d x ≠ 0) : τ ≤ ‖pre (gen T) z (k+1) x‖ := by
    apply sep
    by_contra! no
    exact hx (zero x no)
  obtain ⟨U,hu,off,hp,err⟩ := cyclic_interpolation T z nil hk hz hn _
    (pre_regular (gen T) y hy d le_rfl) ht he ok
  exact ⟨U,hu,fun x h => off x (zero x h),hp,err⟩

#print axioms gen_nil
#print axioms as_poly
#print axioms cyclic_interpolation
#print axioms coefficient_interpolation
#check @cyclic_interpolation
#check @coefficient_interpolation
end OrbitField
