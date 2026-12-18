import JoinInterpolation

set_option autoImplicit false
noncomputable section
namespace JoinPrice
open JoinInterpolation Finset

def terms (I : Finset ℕ) (B : ℕ) := I ×ˢ slots B

def exponent (d : ℕ) (p : ℕ × ℕ) := p.1 + (d-1)*p.2

def degrees (I : Finset ℕ) (B d : ℕ) := (terms I B).image (exponent d)

theorem degree_lower (I : Finset ℕ) (B d : ℕ) (hI : ∀ e ∈ I, B ≤ e) :
    ∀ j ∈ degrees I B d, B ≤ j := by
  intro j hj
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
  exact (hI _ (mem_product.mp hp).1).trans (Nat.le_add_right _ _)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def raw (u : ι → ℂ) (target : ℕ → ι → ℂ) (ε : ℂ) (p : ℕ × ℕ) : ℂ :=
  weights u (target p.1) p.2 * (ε ^ p.2)⁻¹

/-- Sum all contributions to the same power, before evaluating on any space. -/
def coefficient (u : ι → ℂ) (target : ℕ → ι → ℂ) (ε : ℂ) (d : ℕ)
    (I : Finset ℕ) (j : ℕ) : ℂ :=
  ∑ p ∈ terms I (Fintype.card ι) with exponent d p = j, raw u target ε p

/-- A bound fixed once the extension parameter is chosen, independent of the target. -/
def budget (u : ι → ℂ) (ε : ℂ) (d : ℕ) (I : Finset ℕ) (M : ℝ) : ℝ :=
  ∑ p ∈ terms I (Fintype.card ι),
    (M * ∑ i, ‖(cardPoly u i).coeff p.2‖) * ‖(ε ^ p.2)⁻¹‖ * (exponent d p : ℝ)

theorem evaluate {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : ι → ℂ) (target : ℕ → ι → ℂ) (ε : ℂ) (d : ℕ) (I : Finset ℕ) (W : E →L[ℂ] E) :
    ∑ e ∈ I, lift u (target e) ε d e W =
      ∑ j ∈ degrees I (Fintype.card ι) d, coefficient u target ε d I j • W^j := by
  let S := terms I (Fintype.card ι)
  have hm : ∀ p ∈ S, exponent d p ∈ degrees I (Fintype.card ι) d :=
    fun _ hp => mem_image_of_mem _ hp
  calc
    _ = ∑ p ∈ S, raw u target ε p • W^(exponent d p) := by
      unfold S terms
      rw [sum_product]
      rfl
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to hm]
      refine sum_congr rfl fun j _ => ?_
      rw [coefficient, sum_smul]
      refine sum_congr rfl fun p hp => ?_
      rw [(mem_filter.mp hp).2]

theorem price_bound (u : ι → ℂ) (target : ℕ → ι → ℂ) (ε : ℂ) (d : ℕ) (I : Finset ℕ)
    {M : ℝ} (hM : ∀ e ∈ I, ∀ i, ‖target e i‖ ≤ M) :
    (∑ j ∈ degrees I (Fintype.card ι) d, ‖coefficient u target ε d I j‖ * (j : ℝ)) ≤
      budget u ε d I M := by
  have hm : ∀ p ∈ terms I (Fintype.card ι), exponent d p ∈ degrees I (Fintype.card ι) d :=
    fun _ hp => mem_image_of_mem _ hp
  unfold budget
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun j _ => ?_
  unfold coefficient
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg j)).trans
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hs,he⟩ := mem_filter.mp hp
  rw [he, raw, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (weight_bound u (target p.1) p.2 (hM _ (mem_product.mp hs).1))
      (norm_nonneg _)) (Nat.cast_nonneg j)

#print axioms degree_lower
#print axioms evaluate
#print axioms price_bound
end JoinPrice
