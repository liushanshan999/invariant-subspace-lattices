import OrbitOrdinaryState
import OrbitTowerEdge

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Tower.Ordinary
open OrbitClosed OrbitRows OrbitRows.Splice OrbitRows.Splice.Geo Carry Assembly Module
attribute [local instance] Growth.dockEq Growth.stepEq Growth.spaceEq tailEq newEq

variable {P : Type} [SemilatticeSup P] [OrderBot P] {ε : ℝ} {h : Fund.Rates ε} {n m k : ℕ}
    {s : State P h n} {K : Type} [Fintype K] [DecidableEq K]
    {q : Fin m → Rule (s.J ⊕ K)}
    {p₀ : Prepay s.table s.G (weight n) n s.C s.A s.R (Round.cost n s.cap)}
    (x : Built s k q p₀)

theorem visit (hk : n = Round.ordinary k) (i : ℕ) (hi : n = Round.ordinary i) :
    ∃ c, Nat.factorial (i+1) ∣ c ∧ 0 < c ∧ c < x.p.next ∧
      Good (x.C^c) 20 ∧ Good (((changeOf x).conj x.C)^c) 20 ∧
      Bound (fun v : s.X => (x.C^c) (oldAt (route x) (unitCol v)) -
        oldAt (route x) (Schedule.u i • unitCol v + Schedule.v i • s.T (unitCol v)))
        (h.w n - h.w (n+1)) := by
  have same : i = k := Round.ordinary_strict.injective (hi.symm.trans hk)
  subst i
  rw [changeOf,x.conj]
  exact ⟨x.p.k,x.size.div,x.size.positive,x.size.lt,x.phys.high,x.aux.high,x.phys.affine⟩

theorem aux :
    Stable ((changeOf x).conj x.C)
      (diag (route x) (s.G.conj s.T) (s.G.conj s.T) (shift x)) s.d
        (h.w n - h.w (n+1)) := by
  rw [changeOf,x.conj]
  exact x.aux.low

variable {x} {l : Schedule.Labels P (s.J ⊕ K)} (y : Payment x l)

theorem Payment.edge (hk : n = Round.ordinary k)
    (labels : ∀ j, l.label (.inl j) = s.l.label j)
    (rules : CompleteRules (Set.range (marks l.label)) q) : Nonempty (Edge s y.state) := by
  have off : (n ∉ Set.range Round.ordinary) = False :=
    eq_false (fun hn => hn ⟨k,hk.symm⟩)
  refine ⟨{
    Z := side x
    e := route x
    L := shift x
    F := read x
    grow := x.size.grow
    dec := y.dec
    low := x.phys.low
    aux := aux x
    shift := x.shift
    pure := fun j => ⟨Sum.inl j,labels j,x.preserve j⟩
    move := fun j => ⟨Sum.inl j,labels j,y.transfer j⟩
    wire := ⟨_,_,Assembly.wire s.b s.ht s.G (weight n) K (cut s.J K) m x.p⟩
    fix := x.fix s.cost.le labels rules
    run := ?_
    visit := visit x hk
    joins := fun _ => x.joins labels rules
  }⟩
  rw [off]
  exact y.adv

#print axioms visit
#print axioms aux
#print axioms Payment.edge
end OrbitSeq.Tower.Ordinary
