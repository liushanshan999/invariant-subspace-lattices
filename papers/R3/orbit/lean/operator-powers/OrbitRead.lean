import OrbitChain

set_option autoImplicit false
noncomputable section
namespace OrbitInsert
open OrbitRows Module Finset
variable {J X : Type} [Fintype X] [DecidableEq X] {d : ℕ}

theorem input_bound (U : Op X) {M : ℝ} (hU : Good U M) (v : X → ℂ) (x : X) :
    ‖U v x‖ ≤ mass v * M := by
  have eq : v = ∑ i, v i • unitCol i := by
    funext j
    simp [unitCol, Finset.sum_apply]
  conv_lhs => rw [eq]
  rw [map_sum,Finset.sum_apply,mass,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [map_smul,Pi.smul_apply,smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left ((single_le_sum (fun j _ => norm_nonneg (U (unitCol i) j))
    (mem_univ x)).trans (hU.1 i)) (norm_nonneg _)

theorem output_bound (b : Basis J ℂ (X → ℂ)) (U : Op X) {M : ℝ} (hU : Good U M)
    (v : X → ℂ) (j : J) :
    ‖b.repr (U v) j‖ ≤ mass v * M * price b j := by
  have eq : U v = ∑ i, U v i • unitCol i := by
    funext x
    simp [unitCol,Finset.sum_apply]
  conv_lhs => rw [eq]
  rw [map_sum,Finsupp.finset_sum_apply,price,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (input_bound U hU v i) (norm_nonneg _)

/-- Read both endpoint actions on the first vector of each old chain. -/
def readMap (b : Basis (J × Fin d) ℂ (X → ℂ)) (hd : 0 < d) :
    (Bool → Op X) →ₗ[ℂ] (ℕ → J × Bool → ℂ) where
  toFun U l i := if h : l < d then b.repr ((U i.2) (b (i.1,⟨0,hd⟩))) (i.1,⟨l,h⟩) else 0
  map_add' U V := by
    funext l i
    simp only [Pi.add_apply,LinearMap.add_apply, map_add,Finsupp.add_apply]
    split <;> simp
  map_smul' c U := by
    funext l i
    simp only [Pi.smul_apply,LinearMap.smul_apply,map_smul,Finsupp.smul_apply,RingHom.id_apply]
    split <;> simp

variable [Fintype J]

def oldCost (b : Basis (J × Fin d) ℂ (X → ℂ)) := (∑ i, mass (b i)) * ∑ i, price b i

theorem read_bound (b : Basis (J × Fin d) ℂ (X → ℂ)) (hd : 0 < d)
    (U : Bool → Op X) {M : ℝ} (hm : 0 ≤ M) (hU : ∀ k, Good (U k) M) (l : ℕ) (i : J × Bool) :
    ‖readMap b hd U l i‖ ≤ M * oldCost b := by
  have h₁ (a : J × Fin d) : 0 ≤ mass (b a) := sum_nonneg fun _ _ => norm_nonneg _
  have h₂ (a : J × Fin d) : 0 ≤ price b a := price_nonneg b a
  have ml : 0 ≤ ∑ a, mass (b a) := sum_nonneg fun a _ => h₁ a
  have mp : 0 ≤ ∑ a, price b a := sum_nonneg fun a _ => h₂ a
  change ‖if h : l < d then b.repr ((U i.2) (b (i.1,⟨0,hd⟩))) (i.1,⟨l,h⟩) else 0‖ ≤ _
  unfold oldCost
  split
  · rename_i hl
    rw [← mul_assoc,mul_comm M]
    exact (output_bound b _ (hU i.2) _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (single_le_sum (fun a _ => h₁ a) (mem_univ _)) hm)
      (single_le_sum (fun a _ => h₂ a) (mem_univ _)) (h₂ _) (mul_nonneg ml hm))
  · rw [norm_zero]; exact mul_nonneg hm (mul_nonneg ml mp)

#print axioms input_bound
#print axioms output_bound
#print axioms read_bound
end OrbitInsert
