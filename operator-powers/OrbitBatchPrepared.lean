import OrbitBatchTail

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy OrbitRows.Splice.Geo Filter
open scoped ENNReal

/-- The two types of active intervals are contained in the same gap
between consecutive ordinary turns. -/
theorem batch_window (p : Scale) (m : ℕ) :
    ∀ᶠ k in atTop,
      let N := if p.val = ∞ then Round.beginMax k else Round.beginFinite k
      let L := if p.val = ∞ then k+1 else Round.duration (Round.weight k) p.val.toReal
      m ≤ N ∧ 0 < L ∧ Round.beginFinite k ≤ N ∧ N+L ≤ Round.ordinary (k+1) := by
  filter_upwards [Round.late.2.1.eventually (eventually_ge_atTop m),
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_ge_atTop p.val.toReal)] with k hm hk
  obtain ⟨_,h₁,h₂⟩ := Round.order k
  by_cases hp : p.val = ∞
  · simp only [if_pos hp]
    exact ⟨hm.trans h₁.le,Nat.succ_pos _,h₁.le,(Round.next k).ge⟩
  simp only [if_neg hp]
  obtain ⟨_,_,_,pos,len,_⟩ := Round.active (k := k) (real_one_le p hp) hk
  exact ⟨hm,pos,le_rfl,(Nat.add_le_add_left len _).trans h₂.le⟩

variable {X J Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)]
    {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (g : a.Copies Z)
    (Allowed : ∀ n, ((X n → ℂ) → Act (X n)) → Prop) (p : Scale)

theorem prepared (h : d.Plan g Allowed p) : d.Prepared g p := by
  intro i hi y hy
  let t := fun j => Classical.choice (representatives (r.cuts p) hi j)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (h.step i hi y hy)
  filter_upwards [batch_window p m] with k hk
  obtain ⟨hn,hl,lo,up⟩ := hk
  apply d.ready_from_steps g Allowed p h t
  intro n hN U hU
  refine hm n (hn.trans hN) _ _ hN hl ?_ t U hU
  intro ha
  exact (Round.write_level (lo.trans hN) (ha.trans_le up)).1

#print axioms batch_window
#print axioms prepared
#check @prepared
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
