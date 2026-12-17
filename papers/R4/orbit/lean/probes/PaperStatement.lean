import OrbitStatementCheck
import ThinLinear
import ThinPrime

set_option autoImplicit false
open OrbitSeq OrbitClosed Filter Topology Set Polynomial

/- A reader's check of Theorem 1, external to the frozen import closure.
   Take the witnesses only once. In particular, the arbitrary-set
   equivalence and absolute convergence must use the same operator
   as the strong approximation, generators and quotient statement. -/
def PaperData (P : Type) [SemilatticeSup P] [OrderBot P] (ε : ℝ)
    (M : ∀ p, Idl P → Submodule ℂ (Space p)) : Prop :=
    ∃ (K : ℝ) (B : ℕ → ℕ → ℂ) (T : ∀ p, Space p →L[ℂ] Space p)
      (D : Idl P → Set (ℕ → ℂ)),
      K < 1 + ε ∧
      (∀ r, Summable (fun c => ‖B r c‖) ∧ (∑' c, ‖B r c‖) ≤ K) ∧
      (∀ c, Summable (fun r => ‖B r c‖) ∧ (∑' r, ‖B r c‖) ≤ K) ∧
      (∀ p, ‖T p‖ ≤ K) ∧
      (∀ p (x : Space p) r, Summable (fun c => ‖B r c * x.val c‖) ∧
        HasSum (fun c => B r c * x.val c) ((T p x).val r)) ∧
      (∀ q : ℕ, 0 < q → ∀ f : ℂ[X], ∃ (k : ℕ) (n : ℕ → ℕ), 0 < k ∧
        Tendsto n atTop atTop ∧ (∀ p j, ‖(T p ^ q) ^ n j‖ ≤ (21 : ℝ) ^ k) ∧
        ∀ p (x : Space p), Tendsto (fun j => ((T p ^ q) ^ n j) x) atTop
          (𝓝 (aeval (T p) f x))) ∧
      (∀ I z, z ∈ D I → (Function.support z).Finite) ∧
      (∀ p I, (M p I : Set (Space p)) =
        closure {x : Space p | (fun k => x.val k) ∈ D I}) ∧
      (∀ p I J, M p I ≤ M p J ↔ ∀ i, I.val i = true → J.val i = true) ∧
      (∀ p (x : Space p), ∃! I,
        closure (range fun f : ℂ[X] => aeval (T p) f x) = (M p I : Set (Space p)) ∧
        ∀ q : ℕ, 0 < q → ∀ N : ℕ, closure {y | ∃ n : ℕ, N ≤ n ∧ ((T p ^ q) ^ n) x = y} =
          (M p I : Set (Space p))) ∧
      (∀ p I, ∃ G : Set (M p I), Dense G ∧ IsGδ G ∧ ∀ q : ℕ, 0 < q →
        G = {x : M p I | closure (range fun n : ℕ => ((T p ^ q) ^ n) x.val) =
          (M p I : Set (Space p))}) ∧
      ∀ p (q : ℕ), 0 < q →
        (∀ U : Submodule ℂ (Space p),
          (IsClosed (U : Set (Space p)) ∧ ∀ x ∈ U, (T p ^ q) x ∈ U) ↔ ∃ I, U = M p I) ∧
        (∀ U V : Submodule ℂ (Space p), U < V → IsClosed (U : Set (Space p)) →
          MapsTo (T p ^ q) (U : Set (Space p)) U → MapsTo (T p ^ q) (V : Set (Space p)) V →
          ¬ FiniteDimensional ℂ (↥V ⧸ (U.comap V.subtype))) ∧
        (∀ C : Set (Space p), (IsClosed C ∧ ∀ x ∈ C, (T p ^ q) x ∈ C) ↔
          ∃! A : Set (Idl P), IsClosed A ∧
            (∀ I J, (∀ i, I.val i = true → J.val i = true) → J ∈ A → I ∈ A) ∧
            C = ⋃ I ∈ A, (M p I : Set (Space p))) ∧
        ∀ A : Set (Idl P), IsClosed A →
          (∀ I J, (∀ i, I.val i = true → J.val i = true) → J ∈ A → I ∈ A) →
          A = {I | (M p I : Set (Space p)) ⊆ ⋃ J ∈ A, (M p J : Set (Space p))}

theorem paperStatement
    (P : Type) [SemilatticeSup P] [OrderBot P] [Countable P] [Nontrivial P]
    (ε : ℝ) (hε : 0 < ε) : ∃ M, PaperData P ε M := by
  obtain ⟨K,B,T,D,M,lt,rows,cols,norms,act,powers,finite,core,order,orbits,gens,full⟩ :=
    OrbitSeq.explicit P ε hε
  have absolute (p : Scale) (x : Space p) (r : ℕ) :
      Summable (fun c => ‖B r c * x.val c‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ ((rows r).1.mul_right ‖x‖)
    intro c
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (coord_le p x c) (norm_nonneg _)
  refine ⟨M,K,B,T,D,lt,rows,cols,norms,fun p x r => ⟨absolute p x r,act p x r⟩,
    powers,finite,core,order,orbits,gens,?_⟩
  intro p q hq
  obtain ⟨linear,⟨e,forward,back⟩,gap⟩ := full p q hq
  have formula (A : {A : Set (Idl P) // IsClosed A ∧ Heads.down A}) :
      (e A).val = ⋃ I ∈ A.val, (M p I : Set (Space p)) := by
    rw [forward]
    ext x
    simp only [mem_setOf_eq, mem_iUnion, exists_prop, SetLike.mem_coe]
  refine ⟨?_,gap,?_,?_⟩
  · intro U
    constructor
    · rintro ⟨hc,hi⟩
      exact (linear _ hc).mp hi
    · rintro ⟨I,rfl⟩
      have hc : IsClosed (M p I : Set (Space p)) := by rw [core]; exact isClosed_closure
      exact ⟨hc,(linear _ hc).mpr ⟨I,rfl⟩⟩
  · intro C
    constructor
    · rintro ⟨hc,hi⟩
      let c : {C : Set (Space p) // IsClosed C ∧ MapsTo (T p ^ q) C C} :=
        ⟨C,hc,fun _ hx => hi _ hx⟩
      let A := e.symm c
      refine ⟨A.val,⟨A.property.1,A.property.2,?_⟩,?_⟩
      · rw [← formula A, show e A = c from e.apply_symm_apply c]
      · rintro B' ⟨hc',hd,hb⟩
        have eq : e ⟨B',hc',hd⟩ = c := Subtype.ext ((formula _).trans hb.symm)
        exact congrArg Subtype.val ((e.eq_symm_apply).mpr eq)
    · rintro ⟨A,⟨hc,hd,rfl⟩,_⟩
      rw [← formula ⟨A,hc,hd⟩]
      exact ⟨(e _).property.1,fun _ hx => (e _).property.2 hx⟩
  · intro A hc hd
    let a : {A : Set (Idl P) // IsClosed A ∧ Heads.down A} := ⟨A,hc,hd⟩
    have h := back (e a)
    rw [e.symm_apply_apply, formula] at h
    exact h

#print axioms paperStatement

open ThinPositive CompleteLattice

/- Section 8 uses the product topology on the ideals of K(L).
   Preserve every clause of PaperData under this exact change of labels. -/
def PaperLabels (L : Type) [CompleteLattice L] : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (e : L ≃ Idl (K L)) (F : ∀ p, L → Submodule ℂ (Space p)),
      (∀ x i, (e x).val i = true ↔ i.val ≤ x) ∧
      (∀ p x y, F p x ≤ F p y ↔ x ≤ y) ∧
      PaperData (K L) ε (fun p I => F p (e.symm I))

theorem paperReindex (L : Type) [CompleteLattice L] [Nontrivial L] [IsCompactlyGenerated L]
    (hc : Countable {x : L // IsCompactElement x}) : PaperLabels L := by
  letI : Countable (K L) := hc
  letI : Nontrivial (K L) := compact_nontrivial
  intro ε he
  obtain ⟨M,hM⟩ := paperStatement (K L) ε he
  let e := idealEquiv L
  refine ⟨e,fun p a => M p (e a),fun x i => lower_mem x i,?_,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,order,_⟩ := hM
    exact fun p x y => (order p (e x) (e y)).trans (below_lower x y)
  · have eq : (fun p I => M p (e (e.symm I))) = M := by
      funext p I
      exact congrArg (M p) (e.apply_symm_apply I)
    rw [eq]
    exact hM

theorem paperChain (L : Type) [CompleteLinearOrder L] [Countable L] [Nontrivial L] :
    PaperLabels L := by
  letI := Thin.chain_algebraic L
  exact paperReindex L (by infer_instance)

#print axioms paperReindex
#print axioms paperChain

/- As in Thin.generated_by, retain the two inputs for reindexing rather
   than projecting to the shorter conclusion ThinPositive.Universal. -/
theorem paperLower (P : Type) [PartialOrder P] [Nonempty P] [Countable P] :
    PaperLabels (LowerSet P) := by
  classical
  letI : Nontrivial (LowerSet P) :=
    ⟨⟨LowerSet.Iic (Classical.arbitrary P),⊥,LowerSet.Iic_ne_bot⟩⟩
  have principal (i : P) : IsCompactElement (LowerSet.Iic i) := by
    rw [isCompactElement_iff_le_of_directed_sSup_le]
    intro s _ _ hs
    obtain ⟨a,ha,hi⟩ := LowerSet.mem_sSup_iff.mp (LowerSet.Iic_le.mp hs)
    exact ⟨a,ha,LowerSet.Iic_le.mpr hi⟩
  have generate (x : LowerSet P) :
      sSup {y | ∃ i, LowerSet.Iic i ≤ x ∧ LowerSet.Iic i = y} = x := by
    apply le_antisymm
    · exact sSup_le (by rintro _ ⟨i,hi,rfl⟩; exact hi)
    intro i hi
    exact LowerSet.mem_sSup_iff.mpr
      ⟨LowerSet.Iic i,⟨i,LowerSet.Iic_le.mpr hi,rfl⟩,LowerSet.mem_Iic_iff.mpr le_rfl⟩
  letI : IsCompactlyGenerated (LowerSet P) := by
    constructor
    intro x
    exact ⟨_,by rintro _ ⟨i,_,rfl⟩; exact principal i,generate x⟩
  apply paperReindex
  let f (s : Finset P) := s.sup LowerSet.Iic
  have sub : {x : LowerSet P | IsCompactElement x} ⊆ range f := by
    intro x hx
    let j := {i : P // LowerSet.Iic i ≤ x}
    have he : x ≤ ⨆ i : j, LowerSet.Iic i.val := by
      refine (generate x).ge.trans (sSup_le ?_)
      rintro _ ⟨i,hi,rfl⟩
      exact le_iSup (fun i : j => LowerSet.Iic i.val) ⟨i,hi⟩
    obtain ⟨s,hs⟩ := (isCompactElement_iff x).mp hx j (fun i => LowerSet.Iic i.val) he
    refine ⟨s.image Subtype.val,?_⟩
    unfold f
    rw [Finset.sup_image]
    exact le_antisymm (Finset.sup_le fun i _ => i.property) hs
  exact ((countable_range f).mono sub).to_subtype

#print axioms paperLower
