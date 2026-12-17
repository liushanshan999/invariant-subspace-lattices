import OrbitTower
import OrbitAssemblyMenu

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Tower.Ordinary
open OrbitClosed OrbitRows OrbitRows.Splice OrbitRows.Splice.Geo Carry Assembly Module
attribute [local instance] Growth.dockEq Growth.stepEq Growth.spaceEq tailEq newEq

variable {P : Type} [SemilatticeSup P] [OrderBot P] {ε : ℝ} {h : Fund.Rates ε} {n m : ℕ}
    (s : State P h n) (k : ℕ) {K : Type} [Fintype K] [DecidableEq K]
    (q : Fin m → Rule (s.J ⊕ K))
    (p₀ : Prepay s.table s.G (weight n) n s.C s.A s.R (Round.cost n s.cap))

abbrev cut (J : Type) [Fintype J] (K : Type) [Fintype K] := lower (J ⊕ K)+1

abbrev Built :=
  Step s.b s.T s.ht s.G (weight n) (cut s.J K) q (Schedule.u k) (Schedule.v k)
    (Nat.factorial (k+1)) (h.r n) (h.α/2) (h.w n - h.w (n+1)) p₀.δ
    (Round.cost n s.cap) (h.w n)

theorem build : Nonempty (Built s k q p₀) :=
  Assembly.complete s.b s.T s.ht s.G (weight n) (cut s.J K) q (Schedule.u k)
    (Schedule.v k) (Nat.factorial (k+1)) s.hd (Schedule.allowed k)
    (Nat.factorial_pos _) (half_pos h.pos) (h.lower n) (h.limit n) s.good s.aux
    (h.spend n) p₀.small s.cost (h.positive n)

variable {s k q p₀} (x : Built s k q p₀)

abbrev place := New s.J K s.X s.d (cut s.J K) m x.p
abbrev side := Tail s.J K s.d (cut s.J K) m x.p
abbrev route := e s.J K s.X s.d (cut s.J K) m x.p
abbrev shift := L s.J K s.d (cut s.J K) m x.p
abbrev changeOf := H s.J K s.X s.d (cut s.J K) m x.p s.G (weight n)
abbrev read := F s.b s.G (weight n) K (cut s.J K) m x.p

theorem bounds : Good x.C (h.r (n+1)) ∧ Good ((changeOf x).conj x.C) (h.r (n+1)) := by
  rw [← h.step n, changeOf, x.conj]
  exact ⟨x.phys.good,x.aux.good⟩

theorem advance :
    ∃ A', 0 ≤ A' ∧ Advances s.table (Set.range (marks s.l.label)) (1+2*Fintype.card s.X*s.C)
      False (route x) s.G (weight n) (changeOf x) (read x) x.w s.T x.C (lower s.J)
      (lower (s.J ⊕ K)) n s.A s.R A' (2*p₀.r) (Round.cost n s.cap) :=
  Step.run p₀ x _ _ (weight_le n) s.chart s.hA s.hR s.cost

#print axioms build
#print axioms bounds
#print axioms advance
end OrbitSeq.Tower.Ordinary
