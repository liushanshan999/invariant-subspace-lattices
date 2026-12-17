import OrbitLanePolynomial

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Finset Module Build OrbitField
variable {J X E I : Type} [Fintype X] [PseudoMetricSpace E] {d B : ℕ}
    {b : Basis (J × Fin d) ℂ (X → ℂ)} {T : Op X}

def Action (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X) (B : ℕ)
    (U : E → Act X) : Prop :=
  (∃ M : ℝ, 0 ≤ M ∧ TinyVector U M) ∧ ∀ x, Window b T B (U x)

theorem action_add {U V : E → Act X} (hu : Action b T B U) (hv : Action b T B V) :
    Action b T B (fun x => U x + V x) := by
  obtain ⟨⟨M,hm,u⟩,wu⟩ := hu
  obtain ⟨⟨N,hn,v⟩,wv⟩ := hv
  refine ⟨⟨_,add_nonneg hm hn,?_,?_⟩,?_⟩
  · intro x
    exact (norm_add_le _ _).trans (add_le_add (u.1 x) (v.1 x))
  · intro x y
    rw [add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (u.2 x y) (v.2 x y))
  intro x
  obtain ⟨s,hs⟩ := wu x
  obtain ⟨t,ht⟩ := wv x
  refine ⟨fun a i => s a i + t a i,?_⟩
  intro a i
  simp only [ContinuousLinearMap.add_apply,hs,ht,add_smul,sum_add_distrib,LinearMap.add_apply]

theorem action_sum (s : Finset I) (U : I → E → Act X)
    (h : ∀ i ∈ s, Action b T B (U i)) :
    Action b T B (fun x => ∑ i ∈ s, U i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨0,le_rfl,by simp,by simp⟩,fun _ => ⟨fun _ _ => 0,?_⟩⟩
    simp
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact action_add (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

variable [DecidableEq J]

def localize (b : Basis (J × Fin d) ℂ (X → ℂ)) (a : J) (U : Cyclic (cont T)) :
    Act X := (↑U : Act X) * cont (proj b a)

theorem localized (ht : Extends b T) (a : J) {U : E → Cyclic (cont T)}
    (hu : Regular U) (hp : ∀ x, ∃ p : Polynomial ℂ,
      (↑(U x) : Act X) = Polynomial.aeval (cont T) (Polynomial.X^B * p)) :
    Action b T B (fun x => localize b a (U x)) := by
  obtain ⟨K,hk,s,l⟩ := hu
  let P := cont (proj b a)
  refine ⟨⟨K * ‖P‖,by positivity,?_,?_⟩,?_⟩
  · intro x
    exact (norm_mul_le (↑(U x) : Act X) P).trans
      (mul_le_mul_of_nonneg_right (s x) (norm_nonneg _))
  · intro x y
    change ‖(↑(U x) : Act X) * P - (↑(U y) : Act X) * P‖ ≤ K * ‖P‖ * dist x y
    rw [← sub_mul,mul_right_comm K]
    exact (norm_mul_le _ P).trans (mul_le_mul_of_nonneg_right (l x y) (norm_nonneg _))
  intro x
  obtain ⟨p,hp⟩ := hp x
  refine ⟨fun j i => if j = a then (Polynomial.X^B * p).coeff i else 0,?_⟩
  intro j i
  change (↑(U x) : Act X) (proj b a (b (j,i))) = _
  rw [proj_basis]
  by_cases hj : j = a
  · simp only [if_pos hj,hp]
    exact truncate_poly b T ht p B _
  simp [hj]

#print axioms action_add
#print axioms action_sum
#print axioms localized
end OrbitRows.Splice.Geo
