import OrbitTowerSeed
import OrbitWriterAdvance

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Tower
open OrbitClosed OrbitRows OrbitRows.Splice OrbitRows.Splice.Geo Carry Writer
attribute [local instance] dockDec writerDec sideEq
variable {P : Type} [SemilatticeSup P] [OrderBot P] {ε : ℝ} {h : Fund.Rates ε}
    {n : ℕ} (s : State P h n)

theorem writing (hn : n ∉ Set.range Round.ordinary) :
    ∃ t : State P h (n+1), Nonempty (Edge s t) := by
  obtain ⟨p⟩ := s.prepaid
  obtain ⟨m,q,rules⟩ := make_rules (Set.range (marks s.l.label))
  obtain ⟨w⟩ := Writer.complete s.b s.T s.ht s.G (weight n) p s.l.label q
    s.hd s.good s.aux (half_pos h.pos) (h.lower n) (h.spend n) s.chart s.hA s.hR
    (weight_le n) s.cost s.signal (empty_marks s) rules
  let B := floorBand s.J
  let e := route s.J s.X s.d w.c B m
  letI : Nonempty (Y s.J s.X s.d w.c B m) := enlarge e
  obtain ⟨next,move⟩ := Menu.next s.table e id w.pure
  obtain ⟨A,hA,run⟩ := w.run
  obtain ⟨D,hD,test⟩ := Fund.pick_bound s.l.label w.t
  obtain ⟨ok,dec,paid⟩ := Fund.next_bounds s.ok (mul_nonneg
    (Nat.cast_nonneg (Fintype.card s.J) (α := ℝ)) hD)
  let t : State P h (n+1) :=
    { J := s.J, l := s.l, X := Y s.J s.X s.d w.c B m
      d := sizeOfStep s.d w.c B m, hd := s.hd.trans w.grow
      b := w.t, T := w.W, ht := w.ext, G := Writer.H s.G (weight n) w.c B m s.J s.d
      good := Bound.mono w.good (h.step n).le
      aux := by rw [w.conj]; exact Bound.mono w.good' (h.step n).le
      table := next, A := A, R := 2*p.r, hA := hA, hR := mul_nonneg (by norm_num) p.hr.le
      C := p.D, chart := Writer.change s.G (weight n) w.c B m s.J s.d p.change
      D := D, hD := hD, test := test
      cap := Fund.next s.cap (Fintype.card s.J * D), ok := ok, paid := paid }
  have low := w.low'
  rw [← w.conj] at low
  refine ⟨t,⟨{
    Z := Side s.J s.d w.c B m, e := e, L := Writer.L s.J s.d w.c B m w.ρ
    F := Writer.F s.b s.G (weight n) w.c B m
    grow := w.grow, dec := dec, low := w.low, aux := low, shift := w.shift
    pure := fun j => ⟨j,rfl,w.pure j⟩
    move := fun j => ⟨j,rfl,move j⟩
    wire := ⟨_,_,Writer.wire s.b s.ht s.G (weight n) w.c B m⟩
    fix := w.fix, run := ?_
    visit := fun i hi => (hn ⟨i,hi.symm⟩).elim
    joins := fun h' => (hn h').elim }⟩⟩
  exact ⟨run.fit,run.carry,fun _ => run.deposit trivial⟩

#print axioms writing
end OrbitSeq.Tower
