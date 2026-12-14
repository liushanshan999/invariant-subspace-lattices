import OrbitLaneProject

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Finset Module Build OrbitField OrbitInsert
variable {J X : Type} [Fintype X] {d B : ℕ}
    (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X)

abbrev Act (X : Type) [Fintype X] := (X → ℂ) →L[ℂ] (X → ℂ)

def Window (B : ℕ) (U : Act X) : Prop :=
  ∃ t : J → ℕ → ℂ, ∀ (a : J) (i : Fin d),
    U (b (a,i)) = (∑ l ∈ Ico B d, t a l • T^l) (b (a,i))

theorem window_pair (U : Bool → Act X) (h : ∀ k, Window b T B (U k)) :
    Admissible b T (Ico B d) (fun k => (U k).toLinearMap) := by
  unfold Window at h
  choose t ht using h
  exact ⟨fun l p => t p.2 p.1 l,fun k a i => ht k a i⟩

theorem truncate_poly (ht : Extends b T) (p : Polynomial ℂ) (B : ℕ) (v : X → ℂ) :
    let q := Polynomial.X^B * p
    Polynomial.aeval (cont T) q v = (∑ l ∈ Ico B d, q.coeff l • T^l) v := by
  intro q
  let m := d + q.natDegree + 1
  have h : q.natDegree < m := by unfold m; omega
  have sub : Ico B d ⊆ range m := by
    intro i hi
    have hi' := (mem_Ico.mp hi).2
    exact mem_range.mpr (by unfold m; omega)
  rw [Polynomial.aeval_eq_sum_range' h,ContinuousLinearMap.sum_apply,LinearMap.sum_apply]
  simp only [ContinuousLinearMap.smul_apply,LinearMap.smul_apply,cont_power]
  symm
  apply sum_subset sub
  intro l _ hl
  by_cases hB : B ≤ l
  · have hd : d ≤ l := le_of_not_gt (fun e => hl (mem_Ico.mpr ⟨hB,e⟩))
    rw [← cont_power,pow_eq_zero_of_le hd (cont_nil b T ht),
      ContinuousLinearMap.zero_apply,smul_zero]
  rw [show q.coeff l = 0 from by unfold q; rw [Polynomial.coeff_X_pow_mul',if_neg hB],zero_smul]

#print axioms window_pair
#print axioms truncate_poly
end OrbitRows.Splice.Geo
