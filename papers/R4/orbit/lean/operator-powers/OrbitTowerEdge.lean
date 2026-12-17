import OrbitTower
import OrbitSeqDiag

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Tower
open OrbitClosed OrbitRows OrbitRows.Splice OrbitRows.Splice.Geo Carry
variable {P : Type} [SemilatticeSup P] [OrderBot P] {ε : ℝ} {h : Fund.Rates ε}
    {n : ℕ} (s : State P h n) (t : State P h (n+1))

structure Edge where
  Z : Type
  [fz : Fintype Z]
  [dz : DecidableEq Z]
  e : ((s.X ⊕ s.X) ⊕ Z) ≃ t.X
  L : Op Z
  F : Bool → (t.X → ℂ) →ₗ[ℂ] (s.X → ℂ)
  grow : s.d < t.d
  dec : t.cap ≤ s.cap
  low : Stable t.T (diag e s.T (s.G.conj s.T) L) s.d (h.w n - h.w (n+1))
  aux : Stable (t.G.conj t.T) (diag e (s.G.conj s.T) (s.G.conj s.T) L)
    s.d (h.w n - h.w (n+1))
  shift : ∀ k, 0 < k → k < s.d → Good (L ^ k) 2
  pure : ∀ j, ∃ k, t.l.label k = s.l.label j ∧
    (tail s.b j 0).map (oldAt e) ≤ tail t.b k 0
  move : ∀ j, ∃ k, t.l.label k = s.l.label j ∧
    ∀ v, (j,v) ∈ s.table.items → (k,oldAt e v) ∈ t.table.items
  wire : ∃ D D', Wiring e s.G (weight n) t.G F D D'
  fix : ∀ (I : Idl P) k, ∃ E, Repair.Control s.G.toLinearMap t.G E (Round.cost n s.cap/2) ∧
    (∀ x, E (oldAt e x) = 0) ∧
    (sectionOf t.l.label t.b I).map (F k + E) ≤ sectionOf s.l.label s.b I
  run : Advances s.table (Set.range (marks s.l.label)) (1+2*Fintype.card s.X*s.C)
    (n ∉ Set.range Round.ordinary) e s.G (weight n) t.G F t.b s.T t.T
    (Fintype.card (s.J × Bool)) (Fintype.card (t.J × Bool)) n s.A s.R t.A t.R (Round.cost n s.cap)
  visit : ∀ i, n = Round.ordinary i → ∃ c, Nat.factorial (i+1) ∣ c ∧ 0 < c ∧ c < t.d ∧
    Good (t.T^c) 20 ∧ Good ((t.G.conj t.T)^c) 20 ∧
    Bound (fun x : s.X => (t.T^c) (oldAt e (unitCol x)) -
      oldAt e (Schedule.u i • unitCol x + Schedule.v i • s.T (unitCol x))) (h.w n - h.w (n+1))
  joins : n ∈ Set.range Round.ordinary → ∀ (j : s.J) (S : Finset t.J), S.Nonempty →
    (∀ I : Idl P, (∀ k ∈ S, I.val (t.l.label k) = true) → I.val (s.l.label j) = true) →
    ∃ E : (s.X → ℂ) →ₗ[ℂ] (t.X → ℂ), Bound (coeff E) (h.w n) ∧
      ∀ v ∈ tail s.b j 0, oldAt e v + E v ∈ colours t.b S 0

attribute [instance] Edge.fz Edge.dz

theorem labels (a : Edge s t) :
    Finset.univ.map s.l.label ⊆ Finset.univ.map t.l.label := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨k,hk,_⟩ := a.pure j
  exact Finset.mem_map.mpr ⟨k,Finset.mem_univ _,hk⟩

#print axioms labels
end OrbitSeq.Tower
