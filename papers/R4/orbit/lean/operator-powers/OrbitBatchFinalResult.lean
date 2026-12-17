import OrbitSeqRealize

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open OrbitClosed Set

/-- Joint realization on all complex finite-exponent sequence spaces and
on `c₀`. The matrix, the algebraic cores of all the ideal spaces and the
subsequences in polynomial approximation are shared across the scales. -/
def Realizes (P : Type) [SemilatticeSup P] [OrderBot P] (K : ℝ) : Prop :=
  ∃ (T : ∀ p, Space p →L[ℂ] Space p) (B : ℕ → ℕ → ℂ)
      (family : Idl P → Set (ℕ → ℂ)) (H : ∀ p, Heads P (Space p)),
    BoundedMatrix B K ∧
    (∀ p, ‖T p‖ ≤ K) ∧
    (∀ p r c, coord p r (T p (vec p c)) = B r c) ∧
    (∀ q : ℕ, 0 < q → ∀ h, OrbitPower.Approx T q h) ∧
    (∀ p, (H p).Result (T p)) ∧
    (∀ I z, z ∈ family I → (Function.support z).Finite) ∧
    (∀ p I, ((H p).M I : Set (Space p)) =
      closure {x : Space p | (fun k => coord p k x) ∈ family I}) ∧
    ∀ p (q : ℕ), 0 < q → ∀ U V : Submodule ℂ (Space p), U < V →
      IsClosed (U : Set (Space p)) → MapsTo (T p ^ q) (U : Set (Space p)) U →
      MapsTo (T p ^ q) (V : Set (Space p)) V → ¬ FiniteDimensional ℂ (Gap U V)

theorem Realizes.mono {P : Type} [SemilatticeSup P] [OrderBot P] {K K' : ℝ}
    (h : Realizes P K) (le : K ≤ K') : Realizes P K' := by
  obtain ⟨T,B,f,H,⟨col,row⟩,bound,rest⟩ := h
  exact ⟨T,B,f,H,⟨fun c s => (col c s).trans le,fun r s => (row r s).trans le⟩,
    fun p => (bound p).trans le,rest⟩

#print axioms Realizes.mono
#check @Realizes
end OrbitSeq
