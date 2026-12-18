import OrbitTowerPalette
import OrbitBatchFinal

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Tower.Path
variable {P : Type} [SemilatticeSup P] [OrderBot P] [Countable P]
    {ε : ℝ} {h : Fund.Rates ε}

theorem limit (a : Path P h) : Realizes P (1 + h.α + h.w 0) := by
  exact Windows.realizes (a.stages.copies a.numbering) a.palette
    (fun n => (a.s n).G) h.w (fun n => (a.s n).cap) (fun n => (a.s n).D)
    (fun n => (a.s n).C) (fun n => (a.s n).A) (fun n => (a.s n).R)
    (fun n => (a.edge n).F) (fun n => (a.s n).table) weight
    a.recurrent a.preserved h.vanish a.relations (fun n => (a.s n).ok)
    (fun n => (a.s n).hD) a.budget (fun n => (a.s n).test)
    (fun n => (a.edge n).wire) (fun n => (a.edge n).fix)
    (fun n => (a.s n).chart) (fun n => (a.s n).hA) (fun _ => rfl)
    (fun n => (a.edge n).move) (fun n => (a.edge n).run)

#print axioms limit
end OrbitSeq.Tower.Path
