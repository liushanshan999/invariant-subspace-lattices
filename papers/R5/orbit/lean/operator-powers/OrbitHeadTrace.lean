import OrbitSeqTower
import OrbitGeoColours
import OrbitCorrections

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open OrbitRows OrbitRows.Splice OrbitRows.Splice.Geo OrbitClosed Module Finset
open scoped Classical
variable {P : Type} [SemilatticeSup P] [OrderBot P]
    {J X : Type} [Fintype J] {d : ℕ} (l : J ↪ P)
    (b : Basis (J × Fin d) ℂ (X → ℂ))

def marks (I : Idl P) : Finset J := univ.filter fun j => I.val (l j) = true

theorem mark_iff (I : Idl P) (j : J) : j ∈ marks l I ↔ I.val (l j) = true := by
  simp [marks]

theorem marks_eq (I K : Idl P) (h : ∀ i ∈ univ.map l, I.val i = K.val i) :
    marks l I = marks l K := by
  ext j
  rw [mark_iff,mark_iff,h _ (mem_map.mpr ⟨j,mem_univ _,rfl⟩)]

def sectionOf (I : Idl P) : Submodule ℂ (X → ℂ) := colours b (marks l I) 0

theorem section_mono (I K : Idl P) (h : Below I K) :
    sectionOf l b I ≤ sectionOf l b K := by
  apply colours_le
  intro j hj
  exact colour_le b ((mark_iff l K j).mpr (h _ ((mark_iff l I j).mp hj))) 0

theorem section_basis (I : Idl P) (j : J) (hj : I.val (l j) = true) (k : Fin d) :
    b (j,k) ∈ sectionOf l b I :=
  colour_le b ((mark_iff l I j).mpr hj) 0 (mem_tail b j k (Nat.zero_le _))

theorem section_stable (I : Idl P) (T : Op X) (h : Build.Extends b T) :
    (sectionOf l b I).map T ≤ sectionOf l b I := by
  unfold sectionOf
  rw [← pow_one T,colours_image b h]
  apply colours_le
  intro j hj
  exact (tail_mono b j (Nat.zero_le 1)).trans (colour_le b hj 0)

def pick (i : P) : Op X :=
  b.constr ℂ (fun u => if l u.1 = i then b u else 0)

omit [Fintype J] [SemilatticeSup P] [OrderBot P] in
theorem pick_basis (i : P) (j : J) (k : Fin d) :
    pick l b i (b (j,k)) = if l j = i then b (j,k) else 0 := by
  simp [pick]

theorem pick_miss (I : Idl P) (i : P) (hi : I.val i ≠ true) :
    sectionOf l b I ≤ LinearMap.ker (pick l b i) := by
  apply colours_le
  intro j hj
  apply Submodule.span_le.mpr
  rintro _ ⟨k,_,rfl⟩
  have ne : l j ≠ i := by
    intro e
    exact hi (e ▸ (mark_iff l I j).mp hj)
  change pick l b i (b (j,k)) = 0
  rw [pick_basis,if_neg ne]

theorem pick_rest (I : Idl P) (v : X → ℂ) :
    v - ∑ i ∈ (univ.map l).filter (fun i => I.val i ≠ true), pick l b i v ∈
      sectionOf l b I := by
  classical
  let t := (univ.map l).filter (fun i => I.val i ≠ true)
  let D : Op X := LinearMap.id - ∑ i ∈ t, pick l b i
  have h : ⊤ ≤ (sectionOf l b I).comap D := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,k⟩,rfl⟩
    change D (b (j,k)) ∈ sectionOf l b I
    simp only [D,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.sum_apply]
    by_cases hj : I.val (l j) = true
    · have hz (i : P) (hi : i ∈ t) : pick l b i (b (j,k)) = 0 := by
        rw [pick_basis,if_neg]
        rintro rfl
        exact (mem_filter.mp hi).2 hj
      rw [sum_eq_zero hz,sub_zero]
      exact section_basis l b I j hj k
    have ht : l j ∈ t := mem_filter.mpr ⟨mem_map.mpr ⟨j,mem_univ _,rfl⟩,hj⟩
    rw [sum_eq_single_of_mem (l j) ht,pick_basis,if_pos rfl,sub_self]
    · exact Submodule.zero_mem _
    intro i _ hi
    rw [pick_basis,if_neg (Ne.symm hi)]
  have q : D v ∈ sectionOf l b I := h (show v ∈ (⊤ : Submodule ℂ (X → ℂ)) from
    Submodule.mem_top)
  simpa only [D,t,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.sum_apply] using q

#print axioms mark_iff
#print axioms marks_eq
#print axioms section_mono
#print axioms section_basis
#print axioms section_stable
#print axioms pick_basis
#print axioms pick_miss
#print axioms pick_rest
end OrbitSeq
