import OrbitReaderWrites
import OrbitSeqRealize

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows
open OrbitClosed OrbitLimit Filter Topology Set
variable {X J Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)]
    {P : Type} [SemilatticeSup P] [OrderBot P] [Countable P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}

/-- The fields on active rounds supply all writes. In particular, the
local hypotheses do not ask for separated input vectors or a bound on
the target norm in the changing auxiliary coordinates. -/
theorem from_readers (d : w.Doubles) (g : a.Copies Z) (freq : a.Recurrent)
    (joins : ∀ p, f.Joins p) (packed : d.Packed) (weight : d.t = Round.a)
    {cap : ℕ → ℝ} (cost : r.β = Round.b cap) (ok : ∀ n, 0 < cap n)
    (work : ∀ p, d.Prepared g p) :
    ∃ (T : ∀ p, Space p →L[ℂ] Space p) (B : ℕ → ℕ → ℂ),
      BoundedMatrix B (a.L + a.w 0) ∧
      (∀ p, ‖T p‖ ≤ a.L + a.w 0) ∧
      (∀ p x, Tendsto (fun j => lift p (a.i j) (a.T j) x) atTop (𝓝 (T p x))) ∧
      (∀ r c, Tendsto (fun j => entry (a.i j) (a.T j) r c) atTop (𝓝 (B r c))) ∧
      (∀ p r c, coord p r (T p (vec p c)) = B r c) ∧
      (∀ q : ℕ, 0 < q → ∀ h, OrbitPower.Approx T q h) ∧
      (∀ p, (r.cuts p).heads.toHeads.Result (T p)) ∧
      (∀ I z, z ∈ f.family I → (Function.support z).Finite) ∧
      (∀ p I, ((r.cuts p).heads.toHeads.M I : Set (Space p)) =
        closure {x : Space p | (fun k => coord p k x) ∈ f.family I}) ∧
      ∀ p (q : ℕ), 0 < q → ∀ U V : Submodule ℂ (Space p), U < V →
        IsClosed (U : Set (Space p)) → MapsTo (T p ^ q) (U : Set (Space p)) U →
        MapsTo (T p ^ q) (V : Set (Space p)) V → ¬ FiniteDimensional ℂ (Gap U V) := by
  obtain ⟨T,B,hB,hT,lim,entries,common,powers,closed,gap⟩ :=
    a.realize freq (fun p => (r.cuts p).heads)
      (fun p => (d.field_writes g p packed weight cost ok (joins p) (work p)).choose)
  exact ⟨T,B,hB,hT,lim,entries,common,powers,closed,f.supported,
    fun p => f.closure_family p r,gap⟩

#print axioms from_readers
#check @from_readers
end OrbitSeq.Windows
