import OrbitOrdinaryBuild

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Tower.Ordinary
open OrbitClosed OrbitRows OrbitRows.Splice OrbitRows.Splice.Geo Carry Assembly Module
attribute [local instance] Growth.dockEq Growth.stepEq Growth.spaceEq tailEq newEq

variable {P : Type} [SemilatticeSup P] [OrderBot P] {ε : ℝ} {h : Fund.Rates ε} {n m k : ℕ}
    {s : State P h n} {K : Type} [Fintype K] [DecidableEq K]
    {q : Fin m → Rule (s.J ⊕ K)}
    {p₀ : Prepay s.table s.G (weight n) n s.C s.A s.R (Round.cost n s.cap)}
    (x : Built s k q p₀) (l : Schedule.Labels P (s.J ⊕ K))

structure Payment where
  table : Menu x.w
  transfer : ∀ j v, (j,v) ∈ s.table.items → (Sum.inl j, oldAt (route x) v) ∈ table.items
  A : ℝ
  hA : 0 ≤ A
  adv : Advances s.table (Set.range (marks s.l.label)) (1+2*Fintype.card s.X*s.C)
    False (route x) s.G (weight n) (changeOf x) (read x) x.w s.T x.C (lower s.J)
    (lower (s.J ⊕ K)) n s.A s.R A (2*p₀.r) (Round.cost n s.cap)
  D : ℝ
  hD : 0 ≤ D
  test : ∀ i ∈ Finset.univ.map l.label, Good (pick l.label x.w i) D

theorem pay : Nonempty (Payment x l) := by
  obtain ⟨table,transfer⟩ := Step.menu_next s.b s.T s.ht s.G (weight n)
    (cut s.J K) q (Schedule.u k) (Schedule.v k) (Nat.factorial (k+1)) x s.table
  obtain ⟨A,ha,adv⟩ := advance x
  obtain ⟨D,hd,test⟩ := Fund.pick_bound l.label x.w
  exact ⟨⟨table,transfer,A,ha,adv,D,hd,test⟩⟩

variable {x l} (y : Payment x l)

def Payment.state : State P h (n+1) where
  J := s.J ⊕ K
  l := l
  X := place x
  nx := enlarge (route x)
  d := x.p.next
  hd := s.hd.trans x.size.grow
  b := x.w
  T := x.C
  ht := x.ext
  G := changeOf x
  good := (bounds x).1
  aux := (bounds x).2
  table := y.table
  A := y.A
  R := 2*p₀.r
  hA := y.hA
  hR := mul_nonneg (by norm_num) p₀.hr.le
  C := p₀.D
  chart := Assembly.change s.G (weight n) s.J K s.d (cut s.J K) m x.p p₀.change
  D := y.D
  hD := y.hD
  test := y.test
  cap := Fund.next s.cap (Fintype.card (s.J ⊕ K) * y.D)
  ok := (Fund.next_bounds s.ok (mul_nonneg (Nat.cast_nonneg _) y.hD)).1
  paid := (Fund.next_bounds s.ok (mul_nonneg (Nat.cast_nonneg _) y.hD)).2.2

theorem Payment.dec : y.state.cap ≤ s.cap :=
  (Fund.next_bounds s.ok (mul_nonneg (Nat.cast_nonneg (Fintype.card (s.J ⊕ K))) y.hD)).2.1

#print axioms pay
#print axioms Payment.dec
end OrbitSeq.Tower.Ordinary
