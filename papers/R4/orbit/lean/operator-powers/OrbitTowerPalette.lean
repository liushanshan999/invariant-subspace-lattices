import OrbitTowerStages
import OrbitScheduleHead
import OrbitHeadBridgeLabels

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Tower.Path
open OrbitRows OrbitRows.Splice OrbitRows.Splice.Geo Carry
variable {P : Type} [SemilatticeSup P] [OrderBot P] {ε : ℝ} {h : Fund.Rates ε}
    (a : Path P h)

theorem preserved (n : ℕ) (j : (a.s n).J) :
    ∃ k, (a.s (n+1)).l.label k = (a.s n).l.label j ∧
      (tail (a.s n).b j 0).map (link (a.window.i n) (a.window.i (n+1))) ≤
        tail (a.s (n+1)).b k 0 := by
  rw [← a.old]
  exact (a.edge n).pure j

def palette : a.window.Palette (fun n => (a.s n).J) P where
  label n := (a.s n).l.label
  nonzero n := (a.s n).l.nonzero
  grow := a.increasing
  full := a.full
  basis n := (a.s n).b
  acts n := (a.s n).ht
  inc n := Schedule.pass_section (a.s n).l (a.s (n+1)).l _ _ _ (a.preserved n)

theorem relations (k : ℕ) :
    a.palette.Relations (Round.ordinary k) (h.w (Round.ordinary k)) := by
  intro j S hs force
  obtain ⟨E,hE,join⟩ := (a.edge (Round.ordinary k)).joins ⟨k,rfl⟩ j S hs force
  rw [a.old] at join
  exact ⟨E,hE,join⟩

open Filter Topology

theorem budget :
    Tendsto (fun n => (a.palette.traces n).card * (a.s n).D *
      Round.b (fun m => (a.s m).cap) n) atTop (𝓝 0) := by
  simp only [Windows.Palette.traces,Finset.card_map,Finset.card_univ]
  exact Fund.budget (fun n => (a.s n).J) _ _ (fun n => (a.s n).hD)
    (fun n => (a.s n).ok) a.decreasing (fun n => (a.s n).paid)

#print axioms preserved
#print axioms relations
#print axioms budget
end OrbitSeq.Tower.Path
