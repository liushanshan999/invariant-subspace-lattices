import OrbitCoefficients

set_option autoImplicit false
noncomputable section
namespace OrbitInsert
open OrbitRows OrbitRows.Build JoinPrice JoinInterpolation Module Finset
variable {J X Z : Type} {d : ℕ}

theorem at_index (b : Basis (J × Fin d) ℂ (X → ℂ)) (hd : 0 < d)
    (T : Op X) (ht : Extends b T) (a : J) {l : ℕ} (hl : l < d) :
    (T^l) (b (a,⟨0,hd⟩)) = b (a,⟨l,hl⟩) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ',Module.End.mul_apply,ih (by omega),ht]
    exact dif_pos hl

/-- Membership of each endpoint operator in the direct sum of the
truncated polynomial ideals, stated on a basis of each chain. -/
def Admissible (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X)
    (I : Finset ℕ) (U : Bool → Op X) : Prop :=
  ∃ t : ℕ → J × Bool → ℂ, ∀ (k : Bool) (a : J) (i : Fin d),
    U k (b (a,i)) = (∑ l ∈ I, t l (a,k) • T^l) (b (a,i))

theorem recover (b : Basis (J × Fin d) ℂ (X → ℂ)) (hd : 0 < d)
    (T : Op X) (ht : Extends b T) (I : Finset ℕ) (hi : ∀ l ∈ I, l < d)
    (U : Bool → Op X) (hU : Admissible b T I U) (k : Bool) (a : J) (i : Fin d) :
    U k (b (a,i)) = (∑ l ∈ I, readMap b hd U l (a,k) • T^l) (b (a,i)) := by
  classical
  obtain ⟨t,e⟩ := hU
  have hr (l : ℕ) (hl : l ∈ I) : readMap b hd U l (a,k) = t l (a,k) := by
    change (if h : l < d then b.repr (U k (b (a,⟨0,hd⟩))) (a,⟨l,h⟩) else 0) = _
    rw [dif_pos (hi l hl),e,LinearMap.sum_apply,map_sum,Finsupp.finset_sum_apply]
    rw [sum_eq_single_of_mem l hl]
    · simp [at_index b hd T ht a (hi l hl)]
    intro m hm hml
    have ne : (a, (⟨m,hi m hm⟩ : Fin d)) ≠ (a,⟨l,hi l hl⟩) :=
      fun h => hml (congrArg (fun p => p.2.val) h)
    simp [at_index b hd T ht a (hi m hm),ne]
  rw [e,show (∑ l ∈ I, readMap b hd U l (a,k) • T^l) =
    ∑ l ∈ I, t l (a,k) • T^l from sum_congr rfl fun l hl => by rw [hr l hl]]

theorem stay (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X) (ht : Extends b T)
    (a : J) (i : Fin d) (n : ℕ) :
    (T^n) (b (a,i)) = 0 ∨ ∃ j : Fin d, (T^n) (b (a,i)) = b (a,j) := by
  induction n with
  | zero => exact Or.inr ⟨i,by simp⟩
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    rcases ih with h|⟨j,h⟩
    · exact Or.inl (by rw [h,map_zero])
    rw [h,ht]
    split
    · exact Or.inr ⟨_,rfl⟩
    exact Or.inl rfl

variable [Fintype J] [DecidableEq J]

theorem recover_end (b : Basis (J × Fin d) ℂ (X → ℂ)) (hd : 0 < d)
    (T : Op X) (ht : Extends b T) (U : Bool → Op X)
    (hU : Admissible b T (Ico (Fintype.card (J × Bool)) d) U)
    (D V : Op Z) (k : Bool) (E : (X → ℂ) →ₗ[ℂ] (Z → ℂ))
    (hD : ∀ x, E (T x) = D (E x))
    (hV : ∀ a i, V (E (b (a,i))) = nodes (a,k) • D (E (b (a,i))))
    (x : X → ℂ) :
    model nodes (readMap b hd U) (Ico (Fintype.card (J × Bool)) d) D V (E x) =
      E (U k x) := by
  let I := Ico (Fintype.card (J × Bool)) d
  suffices (model nodes (readMap b hd U) I D V).comp E = E.comp (U k) from
    LinearMap.congr_fun this x
  apply b.ext
  rintro ⟨a,i⟩
  have hn (n : ℕ) : V ((D^n) (E (b (a,i)))) = nodes (a,k) • D ((D^n) (E (b (a,i)))) := by
    rw [← propagate E T D hD n]
    rcases stay b T ht a i n with h|⟨j,h⟩
    · rw [h,map_zero,map_zero,map_zero,smul_zero]
    rw [h,hV]
  rw [LinearMap.comp_apply,LinearMap.comp_apply,
    on_lane nodes _ node_facts.1 node_facts.2.1 I (fun _ h => (mem_Ico.mp h).1) (a,k) D V _ hn,
    recover b hd T ht I (fun _ h => (mem_Ico.mp h).2) U hU k a i,transport_sum E T D hD]

#print axioms at_index
#print axioms recover
#print axioms stay
#print axioms recover_end
end OrbitInsert
