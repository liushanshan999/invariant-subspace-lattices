import OrbitEnds

set_option autoImplicit false
noncomputable section
namespace OrbitInsert
open OrbitRows JoinPrice JoinInterpolation Finset
variable {ι X : Type} [Fintype ι] [DecidableEq ι]

/-- The ideal part of the lifted polynomial localizes on a single
endpoint even when the invariant summands are not mutually orthogonal. -/
theorem on_lane (u : ι → ℂ) (t : ℕ → ι → ℂ) (inj : Function.Injective u)
    (nz : ∀ i, u i ≠ 0) (I : Finset ℕ) (hi : ∀ l ∈ I, Fintype.card ι ≤ l)
    (i : ι) (D Z : Op X) (v : X → ℂ) (h : ∀ n : ℕ, Z ((D^n) v) = u i • D ((D^n) v)) :
    model u t I D Z v = (∑ l ∈ I, t l i • D^l) v := by
  have pow_eq (n : ℕ) : (Z^n) v = ((u i • D)^n) v := by
    induction n with
    | zero => rw [pow_zero,pow_zero]
    | succ n ih =>
      rw [pow_succ',pow_succ' (u i • D),Module.End.mul_apply,Module.End.mul_apply,ih,
        smul_pow,LinearMap.smul_apply,map_smul,h,LinearMap.smul_apply,map_smul]
      rw [smul_comm (u i)]
  rw [← at_endpoint u t inj nz I hi i D,model,model,LinearMap.sum_apply,LinearMap.sum_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [LinearMap.sum_apply,LinearMap.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  rw [LinearMap.smul_apply,LinearMap.smul_apply,Module.End.mul_apply,Module.End.mul_apply,pow_eq]

theorem on_kernel (u : ι → ℂ) (t : ℕ → ι → ℂ) (I : Finset ℕ) (D Z : Op X)
    (v : X → ℂ) (hz : Z v = 0) : model u t I D Z v = 0 := by
  rw [model,LinearMap.sum_apply]
  refine sum_eq_zero fun l _ => ?_
  rw [LinearMap.sum_apply]
  refine sum_eq_zero fun s hs => ?_
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (slot_bounds hs).1.ne'
  rw [LinearMap.smul_apply,Module.End.mul_apply,pow_succ,Module.End.mul_apply,hz,
    map_zero,map_zero,smul_zero]

#print axioms on_lane
#print axioms on_kernel
end OrbitInsert
