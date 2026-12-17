import OrbitNew

set_option autoImplicit false
noncomputable section
namespace OrbitRows
open Module Finset
variable {I X Z : Type} [Fintype I] [Fintype X] [DecidableEq X] [Fintype Z]

def includeOld (X Z : Type) : (X → ℂ) →ₗ[ℂ] (X ⊕ Z → ℂ) where
  toFun x := Sum.elim x (fun _ => 0)
  map_add' _ _ := by funext i; cases i <;> simp
  map_smul' _ _ := by funext i; cases i <;> simp

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem include_basis (b : Basis I ℂ (X → ℂ)) (i : I) :
    includeOld X Z (b i) = padBasis b Z (.inl i) := by
  rw [padBasis,Basis.map_apply]
  funext x
  cases x with
  | inl x =>
    change b i x = (b.prod (Pi.basisFun ℂ Z) (.inl i)).1 x
    rw [Basis.prod_apply_inl_fst]
  | inr z =>
    change 0 = (b.prod (Pi.basisFun ℂ Z) (.inl i)).2 z
    rw [Basis.prod_apply_inl_snd]; rfl

omit [Fintype X] [Fintype Z] in
theorem include_unit [DecidableEq Z] (x : X) :
    includeOld X Z (unitCol x) = unitCol (.inl x) := by
  funext i
  cases i <;> simp [includeOld,unitCol]

theorem rect_budget (b : Basis I ℂ (X → ℂ)) (F : (X → ℂ) →ₗ[ℂ] (Z → ℂ)) {r : ℝ}
    (h : ∀ i, mass (F (b i)) ≤ r) :
    Bound (fun x => F (unitCol x)) ((∑ i, price b i) * r) := by
  have entry (x : X) (z : Z) : ‖F (unitCol x) z‖ ≤ ∑ i, ‖b.repr (unitCol x) i‖ * ‖F (b i) z‖ := by
    conv_lhs => rw [← b.sum_repr (unitCol x)]
    rw [map_sum, Finset.sum_apply]
    apply (norm_sum_le _ _).trans
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, le_refl]
  rw [sum_mul]
  constructor
  · intro x
    apply (sum_le_sum fun z _ => entry x z).trans
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    exact mul_le_mul (single_le_sum (fun t _ => norm_nonneg (b.repr (unitCol t) i))
      (mem_univ x)) (h i) (mass_nonneg _) (price_nonneg b i)
  intro z
  apply (sum_le_sum fun x _ => entry x z).trans
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_left
    ((single_le_sum (fun t _ => norm_nonneg (F (b i) t)) (mem_univ z)).trans (h i))
    (price_nonneg b i)

#print axioms include_basis
#print axioms include_unit
#print axioms rect_budget
end OrbitRows
