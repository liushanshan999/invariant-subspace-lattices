import OrbitReaderReady
import OrbitEnergyWrites

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy Filter Topology
open scoped ENNReal
variable {X J Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)]
    {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (g : a.Copies Z) (p : Scale)
    (packed : d.Packed) (weight : d.t = Round.a) {cap : ℕ → ℝ}
    (cost : r.β = Round.b cap) (ok : ∀ n, 0 < cap n)

include packed weight cost ok in
theorem finite_fields (hp : p.val ≠ ∞) (joins : f.Joins p) (work : d.Prepared g p) :
    ∃ h : Heads.Writes (r.cuts p).heads.toHeads (a.tower p).sections, h.color = f.color p := by
  refine finite_writes (W := Space p) (d.slots p hp) _ _ (f.zero p) (f.join p joins)
    (f.cover p) (f.preserves p) (d.slot_range p) (d.cross_bound p) ?_
  intro i hi y hy
  have hw := work i hi y hy
  simp only [if_neg hp] at hw
  obtain ⟨m,j,u,_,rfl⟩ := hy
  let v := f.basis m (j,u)
  refine ⟨Round.beginFinite, fun k => Round.duration (Round.weight k) p.val.toReal,
    Round.weight, ?_⟩
  let Q (k : ℕ) (A : ℝ) := Nonempty (Energy.Round (d.slots p hp)
      (a.tower p).sections i (put p (a.i m) v) (Round.beginFinite k)
      (Round.duration (Round.weight k) p.val.toReal) (Round.weight k)
      (Fintype.card (X m) * ‖w.G m v‖) A r.β r.β (Space p))
  suffices h : ∀ᶠ k in atTop, ∃ A, Q k A by
    obtain ⟨A,hA⟩ := round_amounts (Q := Q) h
    exact ⟨A, r.β, r.β, Fintype.card (X m) * ‖w.G m v‖, Round.late.2.1,
      d.price_decay p hp, r.vanish, by positivity, r.dec, r.vanish,
      fun n => cost.symm ▸ Round.nonneg cap ok n, hA⟩
  filter_upwards [hw,Round.late.2.1.eventually (eventually_ge_atTop m),
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_ge_atTop p.val.toReal)] with k hk hm kp
  obtain ⟨F,t,A,_,base,test,fit⟩ := hk
  exact ⟨A,d.read_finite g p packed hp hm v (d.active_batch p hp weight cost ok kp)
    t r.dec base test fit⟩

include packed weight cost ok in
theorem sup_fields (joins : f.Joins supScale) (work : d.Prepared g supScale) :
    ∃ h : Heads.Writes (r.cuts supScale).heads.toHeads (a.tower supScale).sections,
      h.color = f.color supScale := by
  refine sup_writes (w.readout supScale) _ _ (f.zero supScale) (f.join supScale joins)
    (f.cover supScale) (f.preserves supScale) (d.cross_bound supScale) ?_
  intro i hi y hy
  have hw := work i hi y hy
  simp only [if_pos (show supScale.val = ∞ from rfl)] at hw
  obtain ⟨m,j,u,_,rfl⟩ := hy
  let v := f.basis m (j,u)
  let Q (k : ℕ) (A : ℝ) := Nonempty (SupRound (w.readout supScale)
      (a.tower supScale).sections i (put supScale (a.i m) v) (Round.beginMax k)
      (k+1) (Fintype.card (X m) * ‖w.G m v‖) A r.β r.β)
  suffices h : ∀ᶠ k in atTop, ∃ A, Q k A by
    obtain ⟨A,hA⟩ := round_amounts (Q := Q) h
    exact ⟨Round.beginMax, fun k => k+1, A, r.β, r.β, Fintype.card (X m) * ‖w.G m v‖,
      Round.late.2.2, tendsto_add_atTop_nat 1, r.vanish, by positivity, r.dec, r.vanish,
      fun n => cost.symm ▸ Round.nonneg cap ok n, hA⟩
  filter_upwards [hw,Round.late.2.2.eventually (eventually_ge_atTop m)] with k hk hm
  obtain ⟨F,t,A,_,base,test,fit⟩ := hk
  refine ⟨A,d.read_sup g packed hm v (Nat.succ_pos k) ?_ t r.dec base test fit⟩
  intro n hn hl
  rw [weight]
  exact Round.max_weight hn hl

include packed weight cost ok in
theorem field_writes (joins : f.Joins p) (work : d.Prepared g p) :
    ∃ h : Heads.Writes (r.cuts p).heads.toHeads (a.tower p).sections, h.color = f.color p := by
  by_cases hp : p.val = ∞
  · have he : p = supScale := Subtype.ext hp
    subst p
    exact d.sup_fields g packed weight cost ok joins work
  exact d.finite_fields g p packed weight cost ok hp joins work

#print axioms finite_fields
#print axioms sup_fields
#print axioms field_writes
#check @field_writes
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
