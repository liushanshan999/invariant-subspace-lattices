import OrbitBankStage

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build

abbrev Blocks (J : Type) (d m l : ℕ) := (J × Fin d) ⊕ ((J × Fin m) × Fin l)

def flatten (J : Type) (d m l : ℕ) : Blocks J d m l ≃ J × Fin (d+m*l) :=
  let rearrange : Blocks J d m l ≃ J × (Fin d ⊕ Fin m × Fin l) := {
    toFun := fun
      | .inl (a,i) => (a,.inl i)
      | .inr ((a,j),i) => (a,.inr (j,i))
    invFun := fun
      | (a,.inl i) => .inl (a,i)
      | (a,.inr (j,i)) => .inr ((a,j),i)
    left_inv := by rintro (⟨a,i⟩|⟨⟨a,j⟩,i⟩) <;> rfl
    right_inv := by rintro ⟨a,i|⟨j,i⟩⟩ <;> rfl }
  rearrange.trans (Equiv.prodCongr (Equiv.refl J)
    ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv))

variable {J X : Type} {d m l : ℕ}

def mainPos (m l : ℕ) (i : Fin d) : Fin (d+m*l) := i.castAdd (m*l)

def auxPos (d : ℕ) (j : Fin m) (i : Fin l) : Fin (d+m*l) :=
  Fin.natAdd d (finProdFinEquiv (j,i))

def links (d m l : ℕ) (t : ℂ) (_ : J) (n : ℕ) : ℂ :=
  if h : n < d+m*l then
    match (flatten Unit d m l).symm ((),⟨n,h⟩) with
    | .inl (_,i) => if i.val+1 < d then 1 else 0
    | .inr ((_,_),i) => if i.val+1 < l then t else 0
  else 0

theorem links_main (t : ℂ) (a : J) (i : Fin d) :
    links d m l t a (mainPos m l i).val = if i.val+1 < d then 1 else 0 := by
  rw [links,dif_pos (mainPos m l i).isLt]
  rw [show ((),mainPos m l i) = flatten Unit d m l (.inl ((),i)) from rfl,
    Equiv.symm_apply_apply]

theorem links_aux (t : ℂ) (a : J) (j : Fin m) (i : Fin l) :
    links d m l t a (auxPos d j i).val = if i.val+1 < l then t else 0 := by
  rw [links,dif_pos (auxPos d j i).isLt]
  rw [show ((),auxPos d j i) = flatten Unit d m l (.inr (((),j),i)) from rfl,
    Equiv.symm_apply_apply]

variable (p : Basis (Blocks J d m l) ℂ (X → ℂ))

def flatBasis := p.reindex (flatten J d m l)

theorem flat_main (a : J) (i : Fin d) :
    flatBasis p (a,mainPos m l i) = p (.inl (a,i)) := by
  rw [show (a,mainPos m l i) = flatten J d m l (.inl (a,i)) from rfl,
    flatBasis,Basis.reindex_apply,Equiv.symm_apply_apply]

theorem flat_aux (a : J) (j : Fin m) (i : Fin l) :
    flatBasis p (a,auxPos d j i) = p (.inr ((a,j),i)) := by
  rw [show (a,auxPos d j i) = flatten J d m l (.inr ((a,j),i)) from rfl,
    flatBasis,Basis.reindex_apply,Equiv.symm_apply_apply]

theorem flat_shift (T : Op X) (t : ℂ)
    (hm : ∀ a i, T (p (.inl (a,i))) =
      if h : i.val+1 < d then p (.inl (a,⟨i.val+1,h⟩)) else 0)
    (ha : ∀ a j i, T (p (.inr ((a,j),i))) =
      if h : i.val+1 < l then t • p (.inr ((a,j),⟨i.val+1,h⟩)) else 0) :
    shift (flatBasis p) (links d m l t) = T := by
  apply p.ext
  rintro (⟨a,i⟩|⟨⟨a,j⟩,i⟩)
  · rw [hm,← flat_main p a i,action,links_main]
    by_cases h : i.val+1 < d
    · rw [if_pos h,dif_pos h,← flat_main p a ⟨_,h⟩,
        dif_pos (show (mainPos m l i).val+1 < d+m*l from
          (mainPos m l (⟨_,h⟩ : Fin d)).isLt),one_smul]
      rfl
    rw [if_neg h,dif_neg h]
    split <;> simp
  rw [ha,← flat_aux p a j i,action,links_aux]
  by_cases h : i.val+1 < l
  · have eq : (auxPos d j i).val+1 = (auxPos d j (⟨_,h⟩ : Fin l)).val := by
      change d+(i.val+l*j.val)+1 = d+(i.val+1+l*j.val)
      omega
    rw [if_pos h,dif_pos h,← flat_aux p a j ⟨_,h⟩,dif_pos (eq.trans_lt (auxPos d j ⟨_,h⟩).isLt)]
    rw [show (⟨(auxPos d j i).val+1,eq.trans_lt (auxPos d j ⟨_,h⟩).isLt⟩ : Fin (d+m*l)) =
      auxPos d j ⟨_,h⟩ from Fin.ext eq]
  rw [if_neg h,dif_neg h]
  split <;> simp

def Acts (T : Op X) (t : ℂ) : Prop :=
  (∀ a i, T (p (.inl (a,i))) =
      if h : i.val+1 < d then p (.inl (a,⟨i.val+1,h⟩)) else 0) ∧
  (∀ a j i, T (p (.inr ((a,j),i))) =
      if h : i.val+1 < l then t • p (.inr ((a,j),⟨i.val+1,h⟩)) else 0)

theorem join_blocks [Fintype J] [Fintype X] [DecidableEq X]
    (q : Basis (Blocks J d m l) ℂ (X → ℂ))
    {T T' : Op X} {t : ℂ} (h : Acts p T t) (h' : Acts q T' t)
    (S : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) (hs : ∀ u, S (p u) = q u)
    (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ A A' : Op X, ∃ s s' : Basis (J × Fin (d+m*l)) ℂ (X → ℂ),
      Extends s A ∧ Extends s' A' ∧
      (∀ u, S (s u) = s' u) ∧ (∀ v, S (A v) = A' (S v)) ∧
      Stable A T N ε ∧ Stable A' T' N ε ∧
      ∀ a k, tail s a k = tail (flatBasis p) a k ∧
        tail s' a k = tail (flatBasis q) a k := by
  have eq (u : J × Fin (d+m*l)) : S (flatBasis p u) = flatBasis q u := by
    rw [flatBasis,flatBasis,Basis.reindex_apply,Basis.reindex_apply,hs]
  obtain ⟨r,hr,_,e,e',f,g,v,v'⟩ :=
    joint_splice (flatBasis p) (flatBasis q) (links d m l t) S eq N he
  rw [flat_shift p T t h.1 h.2] at v
  rw [flat_shift q T' t h'.1 h'.2] at v'
  exact ⟨_,_,_,_,e,e',f,g,v,v',fun a k => ⟨same_tail _ _ _ a k,same_tail _ _ _ a k⟩⟩

#print axioms links_main
#print axioms links_aux
#print axioms flat_main
#print axioms flat_aux
#print axioms flat_shift
#print axioms join_blocks
end OrbitRows.Splice.Geo
