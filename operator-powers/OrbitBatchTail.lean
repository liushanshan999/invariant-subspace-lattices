import OrbitBatchChain

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy OrbitRows OrbitRows.Splice.Geo OrbitRows.Splice.Geo.Carry Filter
variable {X J Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)]
    {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (g : a.Copies Z)
    (Allowed : ∀ n, ((X n → ℂ) → Act (X n)) → Prop) (p : Scale)
    {i : P} {N L : ℕ} {t : ∀ j, Traces (r.cuts p) i j} {y : Space p}
    {U : ∀ n, (X n → ℂ) → Act (X n)}
    (step : ∀ n, N ≤ n → d.Advance p N L t y n (U n) (U (n+1)))

include step in
theorem tail_debit {M : ℝ} (hm : 0 ≤ M) (start : Aux (w.G (N+L)) (U (N+L)) M)
    (n : ℕ) (hn : N+L ≤ n) :
    Aux (w.G n) (U n) (M + (r.β (N+L) - r.β n)) := by
  induction n, hn using Nat.le_induction with
  | base => simpa only [sub_self,add_zero] using start
  | succ n hn ih =>
    have h := (step n ((Nat.le_add_right N L).trans hn)).tail hn _
      (add_nonneg hm (sub_nonneg.mpr (r.dec hn))) ih
    rwa [add_assoc,sub_add_sub_cancel] at h

include step in
theorem tail_fit (h : d.Plan g Allowed p) (hu : ∀ n, Allowed n (U n)) :
    ∃ A, 0 ≤ A ∧ g.FieldFit p (fun n x => U n x x) r.β A := by
  obtain ⟨M,hm,start⟩ := h.bound (N+L) _ (hu _)
  have pos : 0 ≤ M + r.β (N+L) := add_nonneg hm ((r.cuts p).pos _)
  refine ⟨_,pos,?_⟩
  intro x
  filter_upwards [eventually_ge_atTop (N+L)] with n hn
  have ha : Aux (w.G n) (U n) (M + r.β (N+L)) := fun z =>
    Bound.mono (d.tail_debit p step hm start n hn z)
      (add_le_add_left (sub_le_self _ ((r.cuts p).pos n)) _)
  let z := read p (a.i n) x
  obtain ⟨s,c,hfit⟩ := h.fit n _ (hu n) _ pos ha z
  exact ⟨_,_,s,c,hfit,rfl⟩

theorem ready_from_steps (h : d.Plan g Allowed p) (t : ∀ j, Traces (r.cuts p) i j)
    (hs : ∀ n, N ≤ n → ∀ U, Allowed n U →
      ∃ V, Allowed (n+1) V ∧ d.Advance p N L t y n U V) : d.Ready g p i y N L := by
  obtain ⟨U,hu,hz,hstep⟩ := d.active_chain Allowed p N L t y h.zero hs
  obtain ⟨A,ha,hfit⟩ := d.tail_fit g Allowed p hstep h hu
  refine ⟨fun n x => U n x x,t,A,ha,?_,?_,hfit⟩
  · intro x
    exact congrArg (fun v : Act (X N) => v x) (hz x)
  intro n hn
  exact ⟨(hstep n hn).physical,(hstep n hn).auxiliary⟩

#print axioms tail_debit
#print axioms tail_fit
#print axioms ready_from_steps
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
