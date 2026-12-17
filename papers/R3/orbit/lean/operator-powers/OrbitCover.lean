import OrbitTransport

set_option autoImplicit false
noncomputable section
namespace OrbitRows
open Finset

theorem Bound.cover {I J K X : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype X]
    {H : I → X → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (f : J ↪ I) (g : K ↪ I) (hf : Bound (H ∘ f) a) (hg : Bound (H ∘ g) b)
    (all : ∀ i, (∃ j, f j = i) ∨ (∃ k, g k = i) ∨ H i = 0) :
    Bound H (a+b) := by
  classical
  constructor
  · intro i
    rcases all i with ⟨j,rfl⟩ | ⟨k,rfl⟩ | h
    · exact (hf.1 j).trans (le_add_of_nonneg_right hb)
    · exact (hg.1 k).trans (le_add_of_nonneg_left ha)
    · simpa [h] using add_nonneg ha hb
  intro x
  let S := univ.image f
  let T := univ.image g
  have eq : ∑ i, ‖H i x‖ = ∑ i ∈ S ∪ T, ‖H i x‖ := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    rcases all i with ⟨j,rfl⟩ | ⟨k,rfl⟩ | h
    · exact False.elim (hi (mem_union_left T (mem_image_of_mem _ (mem_univ j))))
    · exact False.elim (hi (mem_union_right S (mem_image_of_mem _ (mem_univ k))))
    · simp [h]
  rw [eq]
  apply le_trans (le_add_of_nonneg_right
    (sum_nonneg (s := S ∩ T) (f := fun i => ‖H i x‖) fun _ _ => norm_nonneg _))
  rw [sum_union_inter, show S = univ.image f from rfl, show T = univ.image g from rfl,
    sum_image f.injective.injOn,sum_image g.injective.injOn]
  exact add_le_add (hf.2 x) (hg.2 x)

#print axioms Bound.cover
end OrbitRows
