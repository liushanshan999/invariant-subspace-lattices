import OrbitRepairWire
import OrbitRepairTrace
import OrbitReaderBlocks
import OrbitSeqStep

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Repair
open OrbitSeq OrbitClosed Carry Filter Topology
variable {X J Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)]
    {P : Type} [SemilatticeSup P] [OrderBot P] {a : Windows X}

/-- A family of finite two-port witnesses suffices. In particular the
corrections need not be chosen coherently over the uncountable set of ideals. -/
theorem assemble (g : a.Copies Z) (f : a.Palette J P)
    (w : ∀ n, (X n → ℂ) ≃ₗ[ℂ] (X n → ℂ))
    (β A t : ℕ → ℝ) (F : ∀ n, Bool → (X (n+1) → ℂ) →ₗ[ℂ] (X n → ℂ))
    (dec : Antitone β) (cap : β 0 ≤ 1) (vanish : Tendsto β atTop (𝓝 0))
    (pos : ∀ n, 0 ≤ A n)
    (budget : Tendsto (fun n => (f.traces n).card * A n * β n) atTop (𝓝 0))
    (test : ∀ n i, i ∈ f.traces n → Good (pick (f.label n) (f.basis n) i) (A n))
    (tp : ∀ n, 0 < t n) (tc : ∀ n, t n ≤ 1) (ht : ∀ n, (t n : ℂ) ≠ 0)
    (wire : ∀ n, ∃ D D', Wiring (g.r n).e (w n) (ht n) (w (n+1)) (F n) D D')
    (fix : ∀ n (I : Idl P) k, ∃ D, Control (w n).toLinearMap (w (n+1)) D
      ((β n-β (n+1))/2) ∧ (∀ x, D (oldAt (g.r n).e x) = 0) ∧
      (f.part (n+1) I).map (F n k + D) ≤ f.part n I) :
    ∃ (r : f.Corrections) (w' : r.Frames) (d : w'.Doubles),
      d.Packed ∧ r.β = β ∧ w'.G = w ∧ d.t = t ∧ (∀ n, d.U n = F n false) ∧
      (∀ n u v, d.pack n u v = pairAt (g.r n).e (w n) (ht n) u v) ∧
      (∀ n, F n true = link (a.i (n+1)) (a.i n)) ∧
      (∀ n, oldAt (g.r n).e = link (a.i n) (a.i (n+1))) := by
  choose D D' hw using wire
  have right (n : ℕ) := right_link (g.r n) (hw n)
  simp only [old_link] at fix
  choose E localE sound using fun n => uniform f n (w n).toLinearMap (w (n+1))
    ((β n-β (n+1))/2) (F n) (fix n)
  let R := fun n I => F n true + E n I true
  have eq (n : ℕ) (I : Idl P) : R n I - link (a.i (n+1)) (a.i n) = E n I true := by
    rw [← right]
    exact add_sub_cancel_left _ _
  let r : f.Corrections := {
    β := β
    dec := dec
    cap := cap
    vanish := vanish
    R := R
    localTrace := fun n I K h => by unfold R; rw [localE n I K h]
    skip := fun n I v => by rw [eq]; exact (sound n I true).2.1 v
    small := fun n I => by rw [eq]; exact (sound n I true).1.small
    retreat := fun n I => (sound n I true).2.2 }
  have diff (n : ℕ) (I : Idl P) : r.delta n I = E n I true := eq n I
  let w' : r.Frames := {
    A := A
    pos := pos
    budget := budget
    test := test
    G := w
    old := fun n => old_chart (g.r n) (hw n)
    small := fun n I => by rw [diff]; exact (sound n I true).1.aux }
  let d : w'.Doubles := {
    t := t
    pos := tp
    cap := tc
    j := fun n => second (g.r n)
    inside := fun n => second_inside (g.r n)
    fresh := fun n => second_fresh (g.r n)
    U := fun n => F n false
    phys := fun n => second_phys (g.r n) (hw n)
    aux := fun n => second_aux (g.r n) (hw n)
    D := fun n I => E n I false
    retreat := fun n I => (sound n I false).2.2
    cross := fun n I => by rw [diff]; exact (sound n I true).1.cross
    left := fun n I => (sound n I false).1.cross
    small := fun n I => (sound n I false).1.aux }
  have pack (n : ℕ) (u v : X n → ℂ) :
      d.pack n u v = pairAt (g.r n).e (w n) (ht n) u v :=
    (pair_link (g.r n) (w n) (ht n) u v).symm
  refine ⟨r,w',d,?_,rfl,rfl,rfl,fun _ => rfl,pack,right,fun n => old_link (g.r n)⟩
  intro n u v
  rw [pack]
  exact pair_aux (g.r n) (hw n) u v

#print axioms assemble
#check @assemble
end OrbitRows.Splice.Geo.Repair
