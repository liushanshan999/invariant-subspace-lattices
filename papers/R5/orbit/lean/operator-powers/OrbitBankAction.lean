import OrbitBank
import OrbitPortsPad

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice
open Module Build OrbitInsert
variable {J X : Type} [Fintype J] {L : ℕ}
    (s : Basis ((J × Bool) × Fin L) ℂ (X → ℂ)) (B : ℕ)

theorem bank_zero (a : J) (i : Fin (L+B)) :
    shift (packed s B) (breaks L B) (packed s B (a,atBank L B i)) = 0 := by
  rw [action]
  split
  · rw [breaks,if_neg (by simp only [atBank]; omega),zero_smul]
  · rfl

theorem end_move (a : J) (k : Bool) (i : Fin L) :
    shift (packed s B) (breaks L B) (packed s B (a,atEnd B k i)) =
      if h : i.val+1 < L then packed s B (a,atEnd B k ⟨i.val+1,h⟩) else 0 := by
  rw [action]
  have val : (atEnd B k i).val = if k then L+(L+B+i.val) else i.val := by cases k <;> rfl
  by_cases h : i.val+1 < L
  · have hi : (atEnd B k i).val+1 < Length L B := by unfold Length; split at val <;> omega
    have w : breaks L B a (atEnd B k i).val = 1 := by
      rw [breaks,if_pos (by split at val <;> omega)]
    rw [dif_pos hi,dif_pos h,w,one_smul]
    congr 2
    apply Fin.ext
    cases k <;> rfl
  rw [dif_neg h]
  split
  · rename_i e
    unfold Length at e
    rw [breaks,if_neg (by split at val <;> omega),zero_smul]
  · rfl

theorem unpack (W : Op X) (h : Extends s W) :
    shift (packed s B) (breaks L B) = paired W 0 := by
  apply (padBasis s (Bank J L B)).ext
  rintro (⟨⟨a,k⟩,i⟩|⟨a,i⟩)
  · rw [← include_basis,paired_old,h,← packed_end s B a k i,end_move]
    split
    · rw [packed_end]
    · rw [map_zero]
  · rw [← packed_bank s B a i,bank_zero,packed_bank,paired_zero]
    have hz : crop X (Bank J L B) (padBasis s (Bank J L B) (.inr (a,i))) = 0 := by
      rw [padBasis,Basis.map_apply]
      change (s.prod (Pi.basisFun ℂ _) (.inr (a,i))).1 = _
      rw [Basis.prod_apply_inr_fst]
    rw [hz,map_zero,map_zero]

#print axioms bank_zero
#print axioms end_move
#print axioms unpack
end OrbitRows.Splice
