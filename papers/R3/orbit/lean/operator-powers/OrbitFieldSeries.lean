import OrbitFieldInverse
import Mathlib.Algebra.Ring.GeomSum

set_option autoImplicit false
noncomputable section
namespace OrbitField
open Finset
variable {E R : Type*} [PseudoMetricSpace E] [NormedCommRing R]

theorem Regular.sum (f : ℕ → E → R) (n : ℕ)
    (hf : ∀ j < n, Regular (f j)) : Regular (fun x => ∑ i ∈ range n, f i x) := by
  induction n with
  | zero => simpa using (const (E := E) (0:R))
  | succ n ih =>
    simp only [sum_range_succ]
    exact (ih (fun j hj => hf j (by omega))).add (hf n (by omega))

variable [NormedAlgebra ℂ R] [NormOneClass R]

theorem Regular.embed {f : E → ℂ} (hf : Regular f) :
    Regular (fun x => algebraMap ℂ R (f x)) := by
  obtain ⟨A,ha,a⟩ := hf
  refine ⟨A,ha,?_,?_⟩
  · intro x
    rw [norm_algebraMap']
    exact a.1 x
  intro x y
  rw [← map_sub,norm_algebraMap']
  exact a.2 x y

def series (n : ℕ) (s : R) (z : ℂ) (v : R) :=
  let a := algebraMap ℂ R z
  a * ∑ i ∈ range n, (-s*v*a)^i

omit [NormOneClass R] in
theorem series_inverse {n : ℕ} {s : R} (hn : s^n = 0) {b z : ℂ}
    (hz : z*b = 1) (v : R) :
    series n s z v * (algebraMap ℂ R b + s*v) = 1 := by
  let a := algebraMap ℂ R z
  have h : a * algebraMap ℂ R b = 1 := by rw [← map_mul,hz,map_one]
  have nil : (-s*v*a)^n = 0 := by
    rw [mul_pow,mul_pow,neg_pow,hn,mul_zero,zero_mul,zero_mul]
  calc
    _ = (∑ i ∈ range n, (-s*v*a)^i) * (1 - (-s*v*a)) := by
      change (a * _) * _ = _
      rw [mul_comm a, mul_assoc, mul_add,h]
      ring
    _ = 1 := by rw [geom_sum_mul_neg,nil,sub_zero]

theorem series_regular (n : ℕ) (s : R) {z : E → ℂ} {v : E → R}
    (hz : Regular z) (hv : Regular v) :
    Regular (fun x => series n s (z x) (v x)) := by
  have a : Regular (fun x => algebraMap ℂ R (z x)) := hz.embed
  exact a.mul (Regular.sum (fun i x => (-s*v x*algebraMap ℂ R (z x))^i) n
    (fun i _ => (((const _).mul hv).mul a).pow i))

#print axioms Regular.sum
#print axioms Regular.embed
#print axioms series_inverse
#print axioms series_regular
end OrbitField
