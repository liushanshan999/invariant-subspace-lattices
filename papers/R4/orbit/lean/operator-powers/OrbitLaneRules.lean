import OrbitLaneOutput

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Finset Module
variable {J X : Type} [DecidableEq J] [Fintype J] {m d : ℕ}

def CompleteRules (P : Finset J → Prop) (q : Fin m → Rule J) : Prop :=
  (∀ I, P I → Respects q I) ∧
  ∀ (a : J) (S : Finset J), S.Nonempty → (∀ I, P I → S ⊆ I → a ∈ I) →
    ∃ r, (q r).src = a ∧ team (q r) = S

theorem make_rules (P : Finset J → Prop) : ∃ m, ∃ q : Fin m → Rule J, CompleteRules P q := by
  classical
  let R := {p : J × Finset J // p.2.Nonempty ∧ ∀ I, P I → p.2 ⊆ I → p.1 ∈ I}
  let e := (Fintype.equivFin R).symm
  let row (r : R) : Rule J :=
    ⟨r.val.1,r.property.1.choose,r.val.2.erase r.property.1.choose,notMem_erase _ _⟩
  have eq (r : R) : team (row r) = r.val.2 := insert_erase r.property.1.choose_spec
  refine ⟨_,fun r => row (e r),?_,?_⟩
  · intro I hI r hr ho
    apply (e r).property.2 I hI
    rw [← eq]
    exact insert_subset_iff.mpr ⟨hr,ho⟩
  intro a S hs h
  let r : R := ⟨(a,S),hs,h⟩
  refine ⟨e.symm r,?_⟩
  simp only [e.apply_symm_apply]
  exact ⟨rfl,eq r⟩

variable (b : Basis (J × Fin d) ℂ (X → ℂ))

theorem sum_proj (u : X → ℂ) : (∑ a, proj b a u) = u := by
  have h : ∑ a, proj b a = LinearMap.id := by
    apply b.ext
    rintro ⟨j,i⟩
    simp [LinearMap.sum_apply,proj_basis]
  rw [← LinearMap.sum_apply,h,LinearMap.id_apply]

theorem detect_rule {P : Finset J → Prop} (hp : P ∅) (q : Fin m → Rule J)
    (hq : CompleteRules P q) (a : J) (u : X → ℂ)
    (avoid : ∀ I, P I → a ∉ I → u ∉ colours b I 0) :
    ∃ r, (q r).src = a ∧ ∀ j ∈ team (q r), proj b j u ≠ 0 := by
  classical
  let S := univ.filter (fun j => proj b j u ≠ 0)
  have force (I : Finset J) (hI : P I) (sub : S ⊆ I) : a ∈ I := by
    by_contra h
    apply avoid I hI h
    rw [← sum_proj b u]
    apply Submodule.sum_mem
    intro j hj
    by_cases hn : proj b j u = 0
    · rw [hn]; exact Submodule.zero_mem _
    exact colour_le b (sub (mem_filter.mpr ⟨hj,hn⟩)) 0 (proj_mem b j u)
  have ne : S.Nonempty := by
    by_contra h
    exact notMem_empty a (force ∅ hp (by rw [not_nonempty_iff_eq_empty.mp h]))
  obtain ⟨r,hr,eq⟩ := hq.2 a S ne force
  exact ⟨r,hr,fun j hj => (mem_filter.mp (show j ∈ S by rw [← eq]; exact hj)).2⟩

#print axioms make_rules
#print axioms sum_proj
#print axioms detect_rule
end OrbitRows.Splice.Geo
