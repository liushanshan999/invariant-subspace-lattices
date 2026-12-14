import OrbitBankStage

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Submodule Build

/-- A relation has one distinguished participant and any number of other
participants. A slot is reserved for *every* colour, including nonparticipants. -/
structure Rule (J : Type) where
  src : J
  root : J
  others : Finset J
  separate : root ∉ others

variable {J X : Type} {d H l : ℕ}
    (b : Basis (J × Fin d) ℂ (X → ℂ)) (len : H+l = d)
    (s t : ℂ)

def pos (i : Fin l) : Fin d := ⟨H+i.val,len ▸ Nat.add_lt_add_left i.isLt H⟩

/-- Similarity from a small weighted shift onto a specified suffix. -/
def piece (a : J) (i : Fin l) : X → ℂ :=
  (s * (t⁻¹)^i.val) • b (a,pos len i)

theorem piece_mem (a : J) (i : Fin l) : piece b len s t a i ∈ tail b a H :=
  (tail b a H).smul_mem _ (mem_tail b a _ (Nat.le_add_right H i.val))

theorem piece_step {A : Op X} (ha : Extends b A) (ht : t ≠ 0) (a : J) (i : Fin l) :
    A (piece b len s t a i) =
      if h : i.val+1 < l then t • piece b len s t a ⟨i.val+1,h⟩ else 0 := by
  rw [piece,map_smul,ha]
  have he : (pos len i).val = H+i.val := rfl
  by_cases h : i.val+1 < l
  · rw [dif_pos (by omega),dif_pos h,piece,smul_smul]
    have eq : t * (s * (t⁻¹)^(i.val+1)) = s * (t⁻¹)^i.val := by
      rw [pow_succ,← mul_assoc s,mul_comm _ t⁻¹,← mul_assoc,mul_inv_cancel₀ ht,one_mul]
    rw [show (⟨i.val+1,h⟩ : Fin l).val = i.val+1 from rfl,eq]
    rfl
  rw [dif_neg (by omega),dif_neg h,smul_zero]

def intoTail (a : J) : (Fin l → ℂ) →ₗ[ℂ] (X → ℂ) :=
  (Pi.basisFun ℂ (Fin l)).constr ℂ (piece b len s t a)

theorem onto_tail (hs : s ≠ 0) (ht : t ≠ 0) (a : J) :
    LinearMap.range (intoTail b len s t a) = tail b a H := by
  let e := Pi.basisFun ℂ (Fin l)
  have col (i : Fin l) : intoTail b len s t a (e i) = piece b len s t a i :=
    e.constr_basis ℂ _ i
  apply le_antisymm
  · rw [← Submodule.map_top,← e.span_eq]
    apply map_le_iff_le_comap.mpr
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change intoTail b len s t a (e i) ∈ tail b a H
    rw [col]
    exact piece_mem b len s t a i
  apply span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  let i : Fin l := ⟨j.val-H,by omega⟩
  have eq : pos len i = j := Fin.ext (Nat.add_sub_of_le hj)
  refine ⟨(s * (t⁻¹)^i.val)⁻¹ • e i,?_⟩
  rw [map_smul,col,piece,inv_smul_smul₀ (mul_ne_zero hs (pow_ne_zero _ (inv_ne_zero ht))),eq]

#print axioms piece_mem
#print axioms piece_step
#print axioms onto_tail
end OrbitRows.Splice.Geo
