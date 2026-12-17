import OrbitTheorem

set_option autoImplicit false
noncomputable section
namespace OrbitStatementCheck
open OrbitSeq OrbitClosed Set

/-- The reader's formulation of the closed-set classification, without using
an equivalence in the statement. It quantifies over every subset, including
the empty set. The order condition is inclusion of characteristic functions. -/
theorem all_sets (P : Type) [SemilatticeSup P] [OrderBot P] [Countable P] [Nontrivial P]
    (ε : ℝ) (he : 0 < ε) :
    ∃ (K : ℝ) (B : ℕ → ℕ → ℂ) (T : ∀ p, Space p →L[ℂ] Space p)
      (M : ∀ p, Idl P → Submodule ℂ (Space p)),
      K < 1 + ε ∧
      (∀ r, Summable (fun c => ‖B r c‖) ∧ (∑' c, ‖B r c‖) ≤ K) ∧
      (∀ c, Summable (fun r => ‖B r c‖) ∧ (∑' r, ‖B r c‖) ≤ K) ∧
      (∀ p (x : Space p) r,
        Summable (fun c => ‖B r c * x.val c‖) ∧
        HasSum (fun c => B r c * x.val c) ((T p x).val r)) ∧
      (∀ p I J, M p I ≤ M p J ↔ ∀ i, I.val i = true → J.val i = true) ∧
      ∀ p (q : ℕ), 0 < q →
        (∀ x : Space p, ∃! I, closure (range fun n : ℕ => ((T p ^ q) ^ n) x) =
          (M p I : Set (Space p))) ∧
        (∀ U : Submodule ℂ (Space p),
          (IsClosed (U : Set (Space p)) ∧ ∀ x ∈ U, (T p ^ q) x ∈ U) ↔ ∃ I, U = M p I) ∧
        ∀ C : Set (Space p), (IsClosed C ∧ ∀ x ∈ C, (T p ^ q) x ∈ C) ↔
          ∃! D : Set (Idl P), IsClosed D ∧
            (∀ I J, (∀ i, I.val i = true → J.val i = true) → J ∈ D → I ∈ D) ∧
            C = ⋃ I ∈ D, (M p I : Set (Space p)) := by
  obtain ⟨K,B,T,_,M,lt,rows,cols,_,act,_,_,core,order,orbits,_,classify⟩ :=
    OrbitSeq.explicit P ε he
  have absolute (p : Scale) (x : Space p) (r : ℕ) :
      Summable (fun c => ‖B r c * x.val c‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ ((rows r).1.mul_right ‖x‖)
    intro c
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (coord_le p x c) (norm_nonneg _)
  refine ⟨K,B,T,M,lt,rows,cols,fun p x r => ⟨absolute p x r,act p x r⟩,order,?_⟩
  intro p q hq
  obtain ⟨linear,⟨e,forward,_⟩,_⟩ := classify p q hq
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨I,⟨_,hI⟩,_⟩ := orbits p x
    have eq : closure (range fun n : ℕ => ((T p ^ q) ^ n) x) = (M p I : Set (Space p)) := by
      simpa only [Set.range, Nat.zero_le, true_and] using hI q hq 0
    refine ⟨I,eq,?_⟩
    intro J hj
    have same : M p J = M p I := SetLike.coe_injective (hj.symm.trans eq)
    apply Subtype.ext
    funext i
    exact Bool.eq_iff_iff.mpr ⟨(order p J I).mp same.le i,(order p I J).mp same.ge i⟩
  · intro U
    constructor
    · exact fun h => (linear U h.1).mp h.2
    · rintro ⟨I,rfl⟩
      have hc : IsClosed (M p I : Set (Space p)) := by rw [core]; exact isClosed_closure
      exact ⟨hc,(linear _ hc).mpr ⟨I,rfl⟩⟩
  · intro C
    have formula (D : {D : Set (Idl P) // IsClosed D ∧ Heads.down D}) :
        (e D).val = ⋃ I ∈ D.val, (M p I : Set (Space p)) := by
      rw [forward]
      ext x
      simp only [mem_setOf_eq, mem_iUnion, exists_prop, SetLike.mem_coe]
    constructor
    · intro h
      let c : {C : Set (Space p) // IsClosed C ∧ MapsTo (T p ^ q) C C} :=
        ⟨C,h.1,fun _ hx => h.2 _ hx⟩
      let D := e.symm c
      refine ⟨D.val,⟨D.property.1,D.property.2,?_⟩,?_⟩
      · rw [← formula D, show e D = c from e.apply_symm_apply c]
      · rintro A ⟨hc,hd,ha⟩
        have eq : e ⟨A,hc,hd⟩ = c := Subtype.ext ((formula _).trans ha.symm)
        exact congrArg Subtype.val ((e.eq_symm_apply).mpr eq)
    · rintro ⟨D,⟨hc,hd,rfl⟩,_⟩
      rw [← formula ⟨D,hc,hd⟩]
      exact ⟨(e _).property.1,fun _ hx => (e _).property.2 hx⟩

#print axioms all_sets
end OrbitStatementCheck
