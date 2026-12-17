import OrbitTowerPath
import OrbitWindowsRecurrent
import OrbitRepairLink

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Tower.Path
open OrbitRows OrbitRows.Splice OrbitRows.Splice.Geo Carry
variable {P : Type} [SemilatticeSup P] [OrderBot P] {ε : ℝ} {h : Fund.Rates ε}
    (a : Path P h)

def stages : Stages (fun n => (a.s n).X) (fun n => (a.edge n).Z) where
  d n := (a.s n).d
  grow := a.lengths
  first := (a.s 0).hd
  T n := (a.s n).T
  A n := (a.s n).G.conj (a.s n).T
  e n := (a.edge n).e
  L n := (a.edge n).L
  w := h.w
  vanish := h.vanish
  dec := h.strict.antitone
  small := h.small
  η := h.α
  pos := h.pos
  tiny := h.cap
  init := a.init
  uniform n := ⟨Bound.mono (a.s n).good (h.upper n),Bound.mono (a.s n).aux (h.upper n)⟩
  low n := (a.edge n).low
  aux n := (a.edge n).aux
  shift n := (a.edge n).shift

def numbering : Schedule.Segment (a.s 0).X := Fintype.equivFin _

def window := a.stages.windows a.numbering

theorem old (n : ℕ) : oldAt (a.edge n).e = link (a.window.i n) (a.window.i (n+1)) :=
  Repair.old_link ((a.stages.copies a.numbering).r n)

theorem recurrent : a.window.Recurrent := by
  choose c dvd pos lt power aux affine using fun k =>
    (a.edge (Round.ordinary k)).visit k rfl
  apply a.stages.ordinary a.numbering c dvd
  intro k
  apply a.stages.visit_of_columns a.numbering (pos k) (lt k) (power k) (aux k)
  have bound := affine k
  rw [a.old] at bound
  exact bound

#print axioms old
#print axioms recurrent
end OrbitSeq.Tower.Path
