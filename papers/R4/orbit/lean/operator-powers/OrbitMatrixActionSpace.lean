import OrbitSeqRows

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open scoped ENNReal
variable {B : ℕ → ℕ → ℂ} {K : ℝ}

theorem BoundedMatrix.columns (h : BoundedMatrix B K) (c : ℕ) :
    Summable (fun r => ‖B r c‖) ∧ (∑' r, ‖B r c‖) ≤ K := by
  have a : Summable (fun r => ‖B r c‖) := summable_of_sum_le (fun _ => norm_nonneg _) (h.1 c)
  exact ⟨a,a.tsum_le_of_sum_le (h.1 c)⟩

theorem BoundedMatrix.rows (h : BoundedMatrix B K) (r : ℕ) :
    Summable (fun c => ‖B r c‖) ∧ (∑' c, ‖B r c‖) ≤ K := by
  have a : Summable (fun c => ‖B r c‖) := summable_of_sum_le (fun _ => norm_nonneg _) (h.2 r)
  exact ⟨a,a.tsum_le_of_sum_le (h.2 r)⟩

/-- Passing to the common null-sequence model does not remove any vector
at a finite exponent or change any coordinate or norm. -/
def finiteEquiv (p : Scale) (hp : p.val ≠ ∞) : Ambient p ≃ₗᵢ[ℂ] Space p where
  toFun x := ⟨x,by rw [finite_full p hp]; exact Submodule.mem_top⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

theorem finiteEquiv_coord (p : Scale) (hp : p.val ≠ ∞) (x : Ambient p) (i : ℕ) :
    coord p i (finiteEquiv p hp x) = x i := rfl

#print axioms BoundedMatrix.columns
#print axioms BoundedMatrix.rows
#print axioms finiteEquiv_coord
end OrbitSeq
