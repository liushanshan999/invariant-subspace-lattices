import OrbitTowerBuild
import OrbitTowerLimit
import OrbitExplicit
import OrbitMatrixAction

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open OrbitClosed Set Polynomial Filter Topology

/-- One complex matrix, one family of finite-support cores, all finite
exponents and c₀, and every positive power. The only inputs are the
semilattice and a strictly positive norm tolerance. -/
theorem realization (P : Type) [SemilatticeSup P] [OrderBot P] [Countable P] [Nontrivial P]
    (ε : ℝ) (he : 0 < ε) : ∃ K : ℝ, K < 1 + ε ∧ Realizes P K := by
  let h := Fund.rates he
  obtain ⟨a⟩ := Tower.build P h
  exact ⟨1 + h.α + h.w 0,h.close,a.limit⟩

/-- Expanded formulation. In particular no finite model, auxiliary norm,
retraction, writing scheme, or operator is supplied by the caller. -/
theorem explicit (P : Type) [SemilatticeSup P] [OrderBot P] [Countable P] [Nontrivial P]
    (ε : ℝ) (he : 0 < ε) :
    ∃ (K : ℝ) (B : ℕ → ℕ → ℂ) (T : ∀ p, Space p →L[ℂ] Space p)
      (D : Idl P → Set (ℕ → ℂ)) (M : ∀ p, Idl P → Submodule ℂ (Space p)),
      K < 1 + ε ∧
      (∀ r, Summable (fun c => ‖B r c‖) ∧ (∑' c, ‖B r c‖) ≤ K) ∧
      (∀ c, Summable (fun r => ‖B r c‖) ∧ (∑' r, ‖B r c‖) ≤ K) ∧
      (∀ p, ‖T p‖ ≤ K) ∧
      (∀ p (x : Space p) r, HasSum (fun c => B r c * coord p c x) (coord p r (T p x))) ∧
      (∀ q : ℕ, 0 < q → ∀ f : ℂ[X], ∃ (k : ℕ) (n : ℕ → ℕ), 0 < k ∧
        Tendsto n atTop atTop ∧ (∀ p j, ‖(T p ^ q) ^ n j‖ ≤ (21 : ℝ) ^ k) ∧
        ∀ p (x : Space p), Tendsto (fun j => ((T p ^ q) ^ n j) x) atTop
          (𝓝 (aeval (T p) f x))) ∧
      (∀ I z, z ∈ D I → (Function.support z).Finite) ∧
      (∀ p I, (M p I : Set (Space p)) =
        closure {x : Space p | (fun k => coord p k x) ∈ D I}) ∧
      (∀ p I J, M p I ≤ M p J ↔ Below I J) ∧
      (∀ p (x : Space p), ∃! I,
        closure (range fun f : ℂ[X] => aeval (T p) f x) = (M p I : Set (Space p)) ∧
        ∀ q : ℕ, 0 < q → ∀ N : ℕ, closure {y | ∃ n : ℕ, N ≤ n ∧ ((T p ^ q) ^ n) x = y} =
          (M p I : Set (Space p))) ∧
      (∀ p I, ∃ G : Set (M p I), Dense G ∧ IsGδ G ∧ ∀ q : ℕ, 0 < q →
        G = {x : M p I | closure (range fun n : ℕ => ((T p ^ q) ^ n) x.val) =
          (M p I : Set (Space p))}) ∧
      ∀ p (q : ℕ), 0 < q →
        (∀ U : Submodule ℂ (Space p), IsClosed (U : Set (Space p)) →
          (MapsTo (T p ^ q) (U : Set (Space p)) U ↔ ∃ I, U = M p I)) ∧
        (∃ e : {A : Set (Idl P) // IsClosed A ∧ Heads.down A} ≃
          {C : Set (Space p) // IsClosed C ∧ MapsTo (T p ^ q) C C},
          (∀ A, (e A).val = {x | ∃ I ∈ A.val, x ∈ M p I}) ∧
          ∀ C, (e.symm C).val = {I | (M p I : Set (Space p)) ⊆ C.val}) ∧
        ∀ U V : Submodule ℂ (Space p), U < V → IsClosed (U : Set (Space p)) →
          MapsTo (T p ^ q) (U : Set (Space p)) U → MapsTo (T p ^ q) (V : Set (Space p)) V →
          ¬ FiniteDimensional ℂ (↥V ⧸ (U.comap V.subtype)) := by
  obtain ⟨K,hK,T,B,D,H,rows,bound,entries,powers,result,finite,core,gaps⟩ := realization P ε he
  refine ⟨K,B,T,D,fun p => (H p).M,hK,rows.rows,rows.columns,bound,
    matrix_action entries,powers,finite,core,fun p => (H p).reflects,
    fun p => unique_ideal (H p) (result p) powers,
    fun p => joint_generators (H p) (T p) (result p),?_⟩
  intro p q hq
  obtain ⟨classify,_,equiv⟩ := (result p).2.2 q hq
  exact ⟨classify,equiv,gaps p q hq⟩

#print axioms realization
#print axioms explicit
#check @realization
#check @explicit
end OrbitSeq
