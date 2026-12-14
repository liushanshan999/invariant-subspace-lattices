import OrbitSpliceTail
import OrbitRefPower
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice
open Module Build
variable {J X : Type} {L B : ℕ}

abbrev Length (L B : ℕ) := L + (L+B+L)
abbrev Bank (J : Type) (L B : ℕ) := J × Fin (L+B)

def arrange (J : Type) (L B : ℕ) :
    (((J × Bool) × Fin L) ⊕ Bank J L B) ≃ J × Fin (Length L B) :=
  let split : (((J × Bool) × Fin L) ⊕ Bank J L B) ≃
      J × (Fin L ⊕ Fin (L+B) ⊕ Fin L) := {
    toFun := fun
      | .inl ((a,false),i) => (a,.inl i)
      | .inl ((a,true),i) => (a,.inr (.inr i))
      | .inr (a,i) => (a,.inr (.inl i))
    invFun := fun
      | (a,.inl i) => .inl ((a,false),i)
      | (a,.inr (.inr i)) => .inl ((a,true),i)
      | (a,.inr (.inl i)) => .inr (a,i)
    left_inv := by rintro (⟨⟨a,k⟩,i⟩|⟨a,i⟩); cases k <;> rfl; rfl
    right_inv := by rintro ⟨a,i|i|i⟩ <;> rfl }
  split.trans (Equiv.prodCongr (Equiv.refl J)
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv))

def atEnd (B : ℕ) (k : Bool) (i : Fin L) : Fin (Length L B) :=
  if k then ⟨L+(L+B+i.val),by unfold Length; omega⟩
  else ⟨i.val,by unfold Length; omega⟩

def atBank (L B : ℕ) (i : Fin (L+B)) : Fin (Length L B) :=
  ⟨L+i.val,by unfold Length; omega⟩

def breaks (L B : ℕ) (_ : J) (i : ℕ) : ℂ :=
  if i+1 < L ∨ 2*L+B ≤ i then 1 else 0

variable [Fintype J] (s : Basis ((J × Bool) × Fin L) ℂ (X → ℂ))

def packed (B : ℕ) : Basis (J × Fin (Length L B)) ℂ (X ⊕ Bank J L B → ℂ) :=
  (padBasis s (Bank J L B)).reindex (arrange J L B)

theorem packed_end (B : ℕ) (a : J) (k : Bool) (i : Fin L) :
    packed s B (a,atEnd B k i) = includeOld X _ (s ((a,k),i)) := by
  have e : (a,atEnd B k i) = arrange J L B (.inl ((a,k),i)) := by
    cases k <;> rfl
  rw [e,packed,Basis.reindex_apply,Equiv.symm_apply_apply,include_basis]

theorem packed_bank (B : ℕ) (a : J) (i : Fin (L+B)) :
    packed s B (a,atBank L B i) = padBasis s (Bank J L B) (.inr (a,i)) := by
  have e : (a,atBank L B i) = arrange J L B (.inr (a,i)) := rfl
  rw [e,packed,Basis.reindex_apply,Equiv.symm_apply_apply]

#print axioms packed_end
#print axioms packed_bank
end OrbitRows.Splice
