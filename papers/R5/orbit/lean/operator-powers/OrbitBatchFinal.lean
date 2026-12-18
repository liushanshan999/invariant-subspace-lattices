import OrbitBatchFinalResult
import OrbitBatchRun
import OrbitReaderRealize
import OrbitRepairFrame
import OrbitHeadBridgeJoin

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows
open OrbitClosed OrbitRows OrbitRows.Splice.Geo.Carry OrbitRows.Splice.Geo.Repair Filter Topology
open Palette.Corrections.Frames.Doubles
variable {X J Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)]
    {P : Type} [SemilatticeSup P] [OrderBot P] [Countable P] {a : Windows X}

/-- The prescribed local debit pays both for the retractions and for
the fields. All approximation and classification assertions follow from
the finite layers, their recurrence, and the summability budget. -/
theorem realizes (g : a.Copies Z) (f : a.Palette J P)
    (G : ∀ n, (X n → ℂ) ≃ₗ[ℂ] (X n → ℂ)) (w cap D C A R : ℕ → ℝ)
    (F : ∀ n, Bool → (X (n+1) → ℂ) →ₗ[ℂ] (X n → ℂ)) (table : ∀ n, Menu (f.basis n))
    (ha : ∀ n, (Round.a n : ℂ) ≠ 0)
    (freq : a.Recurrent) (steps : f.PureSteps) (hw : Tendsto w atTop (𝓝 0))
    (relations : ∀ k, f.Relations (Round.ordinary k) (w (Round.ordinary k)))
    (ok : ∀ n, 0 < cap n) (pos : ∀ n, 0 ≤ D n)
    (budget : Tendsto (fun n => (f.traces n).card * D n * Round.b cap n) atTop (𝓝 0))
    (test : ∀ n i, i ∈ f.traces n → Good (pick (f.label n) (f.basis n) i) (D n))
    (wire : ∀ n, ∃ L L', Wiring (g.r n).e (G n) (ha n) (G (n+1)) (F n) L L')
    (fix : ∀ n (I : Idl P) k, ∃ E, Control (G n).toLinearMap (G (n+1)) E
      (Round.cost n (cap n)/2) ∧ (∀ x, E (oldAt (g.r n).e x) = 0) ∧
      (f.part (n+1) I).map (F n k + E) ≤ f.part n I)
    (chart : ∀ n, Chart (G n) (C n)) (positive : ∀ n, 0 ≤ A n)
    (eqA : ∀ n, g.A n = (G n).conj (a.T n))
    (move : ∀ n (j : J n), ∃ k, f.label (n+1) k = f.label n j ∧
      ∀ v, (j,v) ∈ (table n).items → (k,oldAt (g.r n).e v) ∈ (table (n+1)).items)
    (run : ∀ n, Advances (table n) (Set.range (marks (f.label n))) (1+2*Fintype.card (X n)*C n)
      (n ∉ Set.range Round.ordinary) (g.r n).e (G n) (ha n) (G (n+1)) (F n)
      (f.basis (n+1)) (a.T n) (a.T (n+1)) (Fintype.card (J n × Bool))
      (Fintype.card (J (n+1) × Bool)) n (A n) (R n) (A (n+1)) (R (n+1)) (Round.cost n (cap n))) :
    Realizes P (a.L + a.w 0) := by
  obtain ⟨r,w',d,packed,cost,eqG,weight,left,paired,right,old⟩ :=
    assemble g f G (Round.b cap) D Round.a F (Round.decrease cap ok)
      (Round.small_budget cap ok) (Round.vanish cap) pos budget test (fun n => (Round.bounds n).1)
      (fun n => (Round.bounds n).2) ha wire (fun n I k => by
        rw [Round.exact_debit cap ok n]
        exact fix n I k)
  have work := d.prepared_menu g G C A R F table ha chart positive eqG eqA left right paired old
    move (fun n => by
      rw [cost,menuStep,Round.exact_debit cap ok n]
      exact run n)
  obtain ⟨T,B,hB,hT,_,_,common,powers,closed,supported,core,gap⟩ :=
    from_readers d g freq (fun p => f.joins_of_ordinary p steps w hw relations)
      packed weight cost ok work
  exact ⟨T,B,f.family,fun p => (r.cuts p).heads.toHeads,hB,hT,common,powers,closed,
    supported,core,gap⟩

#print axioms realizes
#check @realizes
end OrbitSeq.Windows
