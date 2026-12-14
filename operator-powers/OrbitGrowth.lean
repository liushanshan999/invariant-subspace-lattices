import OrbitGeoBasis

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Growth
open Module Build OrbitInsert
variable {J K X : Type} {d : ℕ}

def index (J K : Type) (d : ℕ) :
    (J × Fin d) ⊕ (K × Fin d) ≃ (J ⊕ K) × Fin d where
  toFun
    | .inl (a,i) => (.inl a,i)
    | .inr (a,i) => (.inr a,i)
  invFun
    | (.inl a,i) => .inl (a,i)
    | (.inr a,i) => .inr (a,i)
  left_inv := by rintro (⟨a,i⟩|⟨a,i⟩) <;> rfl
  right_inv := by rintro ⟨a|a,i⟩ <;> rfl

variable [Fintype K] (K) (b b' : Basis (J × Fin d) ℂ (X → ℂ))

def lifted : Basis ((J ⊕ K) × Fin d) ℂ (X ⊕ K × Fin d → ℂ) :=
  (padBasis b (K × Fin d)).reindex (index J K d)

theorem old (a : J) (i : Fin d) :
    lifted K b (.inl a,i) = includeOld X _ (b (a,i)) := by
  rw [lifted,Basis.reindex_apply,include_basis]
  rfl

theorem extra (a : K) (i : Fin d) :
    crop X _ (lifted K b (.inr a,i)) = 0 := by
  rw [lifted,Basis.reindex_apply,padBasis,Basis.map_apply]
  change (b.prod (Pi.basisFun ℂ _) (.inr (a,i))).1 = _
  rw [Basis.prod_apply_inr_fst]

def breaks : (J ⊕ K) → ℕ → ℂ
  | .inl _, _ => 1
  | .inr _, _ => 0

theorem equation {A : Op X} (h : Extends b A) :
    shift (lifted K b) (breaks K) = paired A 0 := by
  apply (lifted K b).ext
  rintro ⟨a|a,i⟩
  · rw [action,old,paired_old,h]
    split <;> simp [breaks,old]
  rw [action]
  have eq := extra K b a i
  change (fun x => lifted K b (.inr a,i) (.inl x)) = 0 at eq
  have hz : paired A (0 : Op (K × Fin d)) (lifted K b (.inr a,i)) = 0 := by
    change Sum.elim (A _) (0 : K × Fin d → ℂ) = _
    rw [eq,map_zero]
    funext x
    cases x <;> rfl
  rw [hz]
  split <;> simp [breaks]

theorem change (i : (J ⊕ K) × Fin d) :
    extend _ b b' (lifted K b i) = lifted K b' i := by
  rw [lifted,lifted,Basis.reindex_apply,Basis.reindex_apply,extend_basis]

#print axioms old
#print axioms extra
#print axioms equation
#print axioms change
end OrbitRows.Splice.Geo.Growth
