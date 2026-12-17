import OrbitTowerSeed

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Tower
open OrbitClosed OrbitRows
variable {P : Type} [SemilatticeSup P] [OrderBot P] {ε : ℝ} {h : Fund.Rates ε}

structure Path (P : Type) [SemilatticeSup P] [OrderBot P] {ε : ℝ} (h : Fund.Rates ε) where
  s : ∀ n, State P h n
  init : Initial (s 0)
  edge : ∀ n, Edge (s n) (s (n+1))
  full : ∀ i : P, i ≠ ⊥ → ∃ n, i ∈ Finset.univ.map (s n).l.label

/-- The local request is a single label on each ordinary step. Its
index is independent of the sizes and test norms of previous steps. -/
def Succession (h : Fund.Rates ε) (f : ℕ → Schedule.Positive P) : Prop :=
  ∀ n (s : State P h n), ∃ t : State P h (n+1), Nonempty (Edge s t) ∧
    ∀ k, n = Round.ordinary k → (f k).val ∈ Set.range t.l.label

theorem path {f : ℕ → Schedule.Positive P} (hf : Function.Surjective f)
    (step : Succession h f) : Nonempty (Path P h) := by
  obtain ⟨a,init⟩ := start h (f 0)
  let S : ∀ n, State P h n := Nat.rec (motive := State P h) a
    (fun n s => (step n s).choose)
  have next (n : ℕ) : Nonempty (Edge (S n) (S (n+1))) ∧
      ∀ k, n = Round.ordinary k → (f k).val ∈ Set.range (S (n+1)).l.label :=
    (step n (S n)).choose_spec
  refine ⟨⟨S,init,fun n => Classical.choice (next n).1,?_⟩⟩
  intro i hi
  obtain ⟨k,hk⟩ := hf ⟨i,hi⟩
  obtain ⟨j,hj⟩ := (next (Round.ordinary k)).2 k rfl
  refine ⟨Round.ordinary k+1,Finset.mem_map.mpr ⟨j,?_,?_⟩⟩
  · exact @Finset.mem_univ _ (S (Round.ordinary k + 1)).fj j
  exact hj.trans (congrArg Subtype.val hk)

namespace Path
variable (a : Path P h)

theorem increasing : Monotone (fun n => Finset.univ.map (a.s n).l.label) :=
  monotone_nat_of_le_succ fun n => labels _ _ (a.edge n)

theorem decreasing : Antitone (fun n => (a.s n).cap) :=
  antitone_nat_of_succ_le fun n => (a.edge n).dec

theorem lengths : StrictMono (fun n => (a.s n).d) :=
  strictMono_nat_of_lt_succ fun n => (a.edge n).grow

end Path

#print axioms path
#print axioms Path.increasing
#print axioms Path.decreasing
#print axioms Path.lengths
end OrbitSeq.Tower
