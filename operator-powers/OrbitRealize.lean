import OrbitIdeals
import OrbitVisits
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Normed.Group.Quotient

set_option autoImplicit false
noncomputable section
namespace OrbitClosed
open Filter Topology Set Polynomial OrbitLimit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev Gap (U V : Submodule ℂ E) := ↥V ⧸ (U.comap V.subtype)

/-- A nontrivial finite-dimensional invariant subquotient would have an
eigenvector. Its orbit cannot approach both zero and twice itself. -/
theorem infinite_gap (T : E →L[ℂ] E)
    (approach : ∀ x : E, ∀ c : ℂ, ∃ n : ℕ → ℕ,
      Tendsto (fun k => (T ^ n k) x) atTop (𝓝 (c • x)))
    (U V : Submodule ℂ E) (h : U < V) (cl : IsClosed (U : Set E))
    (hu : MapsTo T (U : Set E) U) (hv : MapsTo T (V : Set E) V) :
    ¬ FiniteDimensional ℂ (Gap U V) := by
  intro fin
  let Q := U.comap V.subtype
  letI : IsClosed (Q : Set V) := cl.preimage continuous_subtype_val
  haveI : Nontrivial (↥V ⧸ Q) := by
    obtain ⟨x,hx,hx'⟩ := not_subset_iff_exists_mem_notMem.mp
      (show ¬ (V : Set E) ⊆ U from h.not_ge)
    exact ⟨Q.mkQ ⟨x,hx⟩, 0, fun hz => hx' ((Submodule.Quotient.mk_eq_zero Q).mp hz)⟩
  let S : Module.End ℂ V := T.toLinearMap.restrict (fun _ hx => hv hx)
  let F : Module.End ℂ (↥V ⧸ Q) := Q.mapQ Q S (fun _ hx => hu hx)
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue F
  obtain ⟨v,hv'⟩ := hz.exists_hasEigenvector
  obtain ⟨x,hx⟩ := Q.mkQ_surjective v
  have he (n : ℕ) : Q.mkQ ((S ^ n) x) = z ^ n • v := by
    rw [← hv'.pow_apply]
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', pow_succ' F, Module.End.mul_apply, Module.End.mul_apply, ← ih]
      rfl
  have he' (n : ℕ) : ((S ^ n) x).val = (T ^ n) x.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ' T, Module.End.mul_apply, ContinuousLinearMap.mul_apply, ← ih]
      rfl
  have cont : Continuous Q.mkQ := (Q.mkQ.mkContinuous 1 (fun y => by
    rw [one_mul]
    exact Submodule.Quotient.norm_mk_le Q y)).continuous
  have lim (c : ℂ) : ∃ n : ℕ → ℕ,
      Tendsto (fun k => ‖z‖ ^ n k * ‖v‖) atTop (𝓝 (‖c‖ * ‖v‖)) := by
    obtain ⟨n,hn⟩ := approach x.val c
    have hs : Tendsto (fun k => (S ^ n k) x) atTop (𝓝 (c • x)) := by
      rw [tendsto_subtype_rng]
      simpa only [Function.comp_def, he', Submodule.coe_smul_of_tower] using hn
    refine ⟨n,?_⟩
    simpa only [Function.comp_def, he, map_smul, hx, norm_smul, norm_pow] using
      ((cont.tendsto _).comp hs).norm
  have hpos := norm_pos_iff.mpr hv'.2
  rcases le_total ‖z‖ 1 with hle | hge
  · obtain ⟨n,hn⟩ := lim 2
    have hh := le_of_tendsto' hn (fun k =>
      mul_le_of_le_one_left (norm_nonneg v) (pow_le_one₀ (norm_nonneg z) hle : ‖z‖ ^ n k ≤ 1))
    rw [show ‖(2:ℂ)‖ = 2 by norm_num] at hh
    linarith
  · obtain ⟨n,hn⟩ := lim 0
    have hh := ge_of_tendsto' hn (fun k =>
      le_mul_of_one_le_left (norm_nonneg v) (one_le_pow₀ hge : 1 ≤ ‖z‖ ^ n k))
    rw [norm_zero, zero_mul] at hh
    exact hpos.not_ge hh

variable {P : Type} [SemilatticeSup P] [OrderBot P] [Countable P]
variable {A : Type} {F : A → Type} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℂ (F i)] [∀ i, CompleteSpace (F i)]

/-- One family of limits, one matrix of coefficients, all powers and
all invariant intervals. The construction data are still explicit inputs. -/
theorem from_towers [Nonempty A] (t : ∀ i, Tower (F i)) (h : Frequent t)
    (d : ∀ i, FiniteHeads P (F i))
    (w : ∀ i, Heads.Writes (d i).toHeads (t i).sections)
    (vec : ∀ i, ℕ → F i) (coord : ∀ i, ℕ → F i →L[ℂ] ℂ)
    (M : ℕ → ℕ → ℕ → ℂ)
    (entries : ∀ i j r c, coord i r ((t i).S j (vec i c)) = M j r c) :
    ∃ (T : ∀ i, F i →L[ℂ] F i) (B : ℕ → ℕ → ℂ),
      (∀ i, ‖T i‖ ≤ (t i).L + (t i).w 0) ∧
      (∀ i x, Tendsto (fun j => (t i).S j x) atTop (𝓝 (T i x))) ∧
      (∀ r c, Tendsto (fun j => M j r c) atTop (𝓝 (B r c))) ∧
      (∀ i r c, coord i r (T i (vec i c)) = B r c) ∧
      (∀ q : ℕ, 0 < q → ∀ p, OrbitPower.Approx T q p) ∧
      (∀ i, (d i).toHeads.Result (T i)) ∧
      ∀ i (q : ℕ), 0 < q → ∀ U V : Submodule ℂ (F i), U < V →
        IsClosed (U : Set (F i)) → MapsTo (T i ^ q) (U : Set (F i)) U →
        MapsTo (T i ^ q) (V : Set (F i)) V → ¬ FiniteDimensional ℂ (Gap U V) := by
  obtain ⟨T,bound,lim,powers,cls⟩ := finite_realization _ (visits_of_frequent t h) d w
  obtain ⟨B,hB,he⟩ := common_entries (fun i => (t i).sections) T lim vec coord M entries
  refine ⟨T,B,bound,lim,hB,he,powers,cls,fun i q hq => infinite_gap (T i ^ q) ?_⟩
  intro x c
  obtain ⟨_,n,_,_,_,hl⟩ := powers q hq (C c)
  exact ⟨n,by simpa only [aeval_C, ContinuousLinearMap.algebraMap_apply] using hl i x⟩

#print axioms infinite_gap
#print axioms from_towers
#check @from_towers
end OrbitClosed
