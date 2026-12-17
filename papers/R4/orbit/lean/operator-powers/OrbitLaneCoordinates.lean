import OrbitLaneField

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build OrbitField Submodule Finset
variable {J X E : Type} [Fintype X] {d : ℕ} (b : Basis (J × Fin d) ℂ (X → ℂ))
    (T : Op X) (ht : Extends b T) (a : J) (z : E → X → ℂ)

def entries (i : ℕ) (x : E) :=
  if h : i < d then b.coord (a,⟨i,h⟩) (z x) else 0

omit [Fintype X] in
theorem lane_sum {v : X → ℂ} (hv : v ∈ tail b a 0) :
    (∑ i : Fin d, b.coord (a,i) v • b (a,i)) = v := by
  classical
  have h : ∀ v ∈ tail b a 0, (∑ i : Fin d, b.coord (a,i) v • b (a,i)) = v := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j,_,rfl⟩ := hw
      rw [sum_eq_single j]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [map_add,add_smul,sum_add_distrib,hu,hv]
    | smul t v _ hv =>
      simp only [map_smul,smul_assoc,← smul_sum,hv]
  exact h v hv

include ht in
theorem reconstruct (hd : 0 < d) (x : E) (hx : z x ∈ tail b a 0) :
    expansion (cont T) (b (a,⟨0,hd⟩)) (entries b a z) d x = z x := by
  let v := b (a,⟨0,hd⟩)
  rw [expansion,pre,map_sum,← Fin.sum_univ_eq_sum_range]
  apply Eq.trans _ (lane_sum b a hx)
  apply sum_congr rfl
  intro i _
  rw [entries,dif_pos i.isLt,← Algebra.commutes,← Algebra.smul_def,map_smul]
  have eq : onHead (cont T) v (gen (cont T) ^ i.val) = b (a,i) := by
    change (↑(gen (cont T) ^ i.val) : (X → ℂ) →L[ℂ] (X → ℂ)) v = _
    rw [Subalgebra.coe_pow]
    change (cont T ^ i.val) v = _
    rw [cont_power,move b T ht a _ ⟨0,hd⟩]
    simp
  rw [eq]

variable [PseudoMetricSpace E]

def BoundedField (v : E → X → ℂ) : Prop := ∃ M : ℝ, 0 ≤ M ∧ TinyVector v M

theorem regular_entries (h : BoundedField z) (i : ℕ) (hi : i < d) :
    Regular (entries b a z i) := by
  obtain ⟨K,hk,s,l⟩ := h
  let L := (b.coord (a,⟨i,hi⟩)).toContinuousLinearMap
  refine ⟨‖L‖ * K,by positivity,?_,?_⟩
  · intro x
    rw [entries,dif_pos hi]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (s x) (norm_nonneg _))
  intro x y
  rw [entries,entries,dif_pos hi,dif_pos hi,← map_sub,mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (l x y) (norm_nonneg _))

#print axioms lane_sum
#print axioms reconstruct
#print axioms regular_entries
end OrbitRows.Splice.Geo
