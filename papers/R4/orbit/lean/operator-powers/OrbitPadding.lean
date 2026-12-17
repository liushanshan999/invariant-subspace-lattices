import OrbitEdgeCost
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.StdBasis

set_option autoImplicit false
noncomputable section
namespace OrbitRows
open Module Finset
variable {I X : Type*} (b : Basis I ℂ (X → ℂ)) (Y : Type*) [Fintype Y]

/-- Retain an arbitrary oblique basis on the old coordinates and use
singleton vectors on the new ones. The latter can grow without limit. -/
def padBasis : Basis (I ⊕ Y) ℂ (X ⊕ Y → ℂ) :=
  (b.prod (Pi.basisFun ℂ Y)).map (LinearEquiv.sumArrowLequivProdArrow X Y ℂ ℂ).symm

variable [Fintype X]

theorem mass_old (i : I) : mass (padBasis b Y (.inl i)) = mass (b i) := by
  rw [mass, Fintype.sum_sum_type, padBasis, Basis.map_apply]
  change (∑ x, ‖(b.prod (Pi.basisFun ℂ Y) (.inl i)).1 x‖) +
    (∑ y, ‖(b.prod (Pi.basisFun ℂ Y) (.inl i)).2 y‖) = _
  rw [Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd]
  simp [mass]

theorem mass_new (y : Y) : mass (padBasis b Y (.inr y)) = 1 := by
  classical
  rw [mass, Fintype.sum_sum_type, padBasis, Basis.map_apply]
  change (∑ x, ‖(b.prod (Pi.basisFun ℂ Y) (.inr y)).1 x‖) +
    (∑ z, ‖(b.prod (Pi.basisFun ℂ Y) (.inr y)).2 z‖) = _
  rw [Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd]
  simp [Pi.basisFun_apply, Pi.single_apply, apply_ite (fun z : ℂ => ‖z‖)]

variable [DecidableEq X] [DecidableEq Y]

theorem price_old (i : I) : price (padBasis b Y) (.inl i) = price b i := by
  rw [price,Fintype.sum_sum_type]
  change (∑ x : X, ‖b.repr (fun z : X => unitCol (Sum.inl x : X ⊕ Y) (.inl z)) i‖) +
    (∑ y : Y, ‖b.repr (fun z : X => unitCol (Sum.inr y : X ⊕ Y) (.inl z)) i‖) = _
  simp [unitCol,price,show (fun _ : X => (0 : ℂ)) = 0 from rfl]
  rfl

theorem price_new (y : Y) : price (padBasis b Y) (.inr y) = 1 := by
  rw [price,Fintype.sum_sum_type]
  change (∑ x : X, ‖(Pi.basisFun ℂ Y).repr
    (fun z : Y => unitCol (Sum.inl x : X ⊕ Y) (.inr z)) y‖) +
    (∑ t : Y, ‖(Pi.basisFun ℂ Y).repr
    (fun z : Y => unitCol (Sum.inr t : X ⊕ Y) (.inr z)) y‖) = _
  simp [Pi.basisFun_repr,unitCol,apply_ite (fun z : ℂ => ‖z‖)]

variable [Fintype I]

/-- The constants precede the choice of the fresh coordinates, the
row lengths, and any permutation of the chain labels. -/
theorem pad_uniform :
    ∃ L P : ℝ, 1 ≤ L ∧ 1 ≤ P ∧ ∀ (Z J : Type*) [Fintype Z] [DecidableEq Z]
      (e : I ⊕ Z ≃ J) (j : J),
      mass ((padBasis b Z).reindex e j) ≤ L ∧ price ((padBasis b Z).reindex e) j ≤ P := by
  let L := 1 + ∑ i, mass (b i)
  let P := 1 + ∑ i, price b i
  have hl : 1 ≤ L := le_add_of_nonneg_right (sum_nonneg fun _ _ => mass_nonneg _)
  have hp : 1 ≤ P := le_add_of_nonneg_right (sum_nonneg fun _ _ => price_nonneg _ _)
  refine ⟨L,P,hl,hp,?_⟩
  intro Z J _ _ e j
  rw [Basis.reindex_apply,show price ((padBasis b Z).reindex e) j =
      price (padBasis b Z) (e.symm j) by simp only [price,Basis.repr_reindex_apply]]
  cases e.symm j with
  | inl i =>
    rw [mass_old,price_old]
    exact ⟨(single_le_sum (fun t _ => mass_nonneg (b t)) (mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one),
      (single_le_sum (fun t _ => price_nonneg b t) (mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)⟩
  | inr z => rw [mass_new,price_new]; exact ⟨hl,hp⟩

#print axioms mass_old
#print axioms mass_new
#print axioms price_old
#print axioms price_new
#print axioms pad_uniform
end OrbitRows
