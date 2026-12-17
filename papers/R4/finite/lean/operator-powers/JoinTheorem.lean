import JoinAdvance
import JoinRealize
import Mathlib.Data.Fintype.Order

set_option autoImplicit false
noncomputable section
namespace JoinTheorem
open JoinLimit JoinSpatial

/-- All stage data are built here. The label of each colour is its nonzero lattice element. -/
theorem data (L : Type) [SemilatticeSup L] [OrderBot L] [Finite L] [Nontrivial L] :
    Nonempty (LocalData L) := by
  classical
  letI := Fintype.ofFinite L
  obtain ⟨i,hi⟩ := exists_ne (⊥ : L)
  letI : Nonempty (Idx L) := ⟨⟨i,hi⟩⟩
  obtain ⟨p⟩ := JoinAdvance.path (Subtype.val : Idx L → L)
  exact JoinRealize.assemble p

theorem diamond : Goal Diamond := by
  letI : Nontrivial Diamond := ⟨Diamond.a,Diamond.b,by decide⟩
  obtain ⟨q⟩ := data Diamond
  exact local_reduction q

theorem finite_lattice (L : Type) [Lattice L] [Finite L] [Nontrivial L] : Goal L := by
  classical
  letI := Fintype.ofFinite L
  letI := Fintype.toOrderBot L
  obtain ⟨q⟩ := data L
  exact local_reduction q

/-- The statement independently spells out the space, invariant subspaces and quotients. -/
theorem explicit (L : Type) [Lattice L] [Finite L] [Nontrivial L] :
    ∃ T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), ‖T‖ < 1 ∧ spectralRadius ℂ T = 0 ∧
      ∃ e : L ≃o {N : Submodule ℂ ℓ²(ℕ, ℂ) // IsClosed (N : Set ℓ²(ℕ, ℂ)) ∧
        ∀ x ∈ N, T x ∈ N}, ∀ a b, a < b →
          ¬ FiniteDimensional ℂ (↥(e b).val ⧸ ((e a).val.comap (e b).val.subtype)) :=
  finite_lattice L

theorem five :
    ∃ (T : Op) (M : Diamond → Space), ‖T‖ < 1 ∧ spectralRadius ℂ T = 0 ∧
      (∀ N : Space, N ∈ Lat T ↔ N = ⊥ ∨ N = M Diamond.a ∨ N = M Diamond.b ∨
        N = M Diamond.c ∨ N = ⊤) ∧
      (∀ i j, Diamond.Middle i → Diamond.Middle j → i ≠ j →
        ¬ M i ≤ M j ∧ M i ⊓ M j = ⊥ ∧ (M i ⊔ M j).topologicalClosure = ⊤) := by
  letI : Nontrivial Diamond := ⟨Diamond.a,Diamond.b,by decide⟩
  obtain ⟨q⟩ := data Diamond
  obtain ⟨T,_,ht,hr,all,pairs⟩ := diamond_from_stages
    (q.g.colours q.s q.stable) q.f q.split q.test
  exact ⟨T,(q.g.colours q.s q.stable).space,ht,hr,all,pairs⟩

/-- The one-element exception is forced even without any spectral restriction. -/
theorem necessary (L : Type) [PartialOrder L] (T : Op) (e : L ≃o ↥(Lat T)) : Nontrivial L := by
  let b : ↥(Lat T) := ⟨⊥,by simp,fun x hx => by
    change x = 0 at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _⟩
  let a : ↥(Lat T) := ⟨⊤,by simp,fun _ _ => Submodule.mem_top⟩
  refine ⟨e.symm b,e.symm a,fun he => ?_⟩
  have h : (⊥ : Space) = ⊤ := congrArg Subtype.val (e.symm.injective he)
  let u : HilbertBasis ℕ ℂ H := default
  have hz : u 0 ∈ (⊥ : Space) := h.symm ▸ (Submodule.mem_top : u 0 ∈ (⊤ : Space))
  exact u.orthonormal.ne_zero 0 (show u 0 = 0 from hz)

theorem exact_scope (L : Type) [Lattice L] [Finite L] : Goal L ↔ Nontrivial L := by
  constructor
  · rintro ⟨T,_,_,e,_⟩
    exact necessary L T e
  · intro h
    exact finite_lattice L

#print axioms data
#print axioms diamond
#print axioms finite_lattice
#print axioms explicit
#print axioms five
#print axioms necessary
#print axioms exact_scope
#check @diamond
#check @finite_lattice
#check @explicit
#check @five
#check @exact_scope
#print JoinLimit.Goal
#print JoinLimit.Lat
#print JoinLimit.Invariant
#print JoinLimit.Gap
end JoinTheorem
