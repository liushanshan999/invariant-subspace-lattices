import OrbitEnergyRounds

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy
open Finset Filter Topology OrbitLimit
variable {P E : Type} [SemilatticeSup P] [OrderBot P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {c : Cuts P E} {w : Readout c} {i : P}

/-- In the maximum norm the physical tail is the part of x outside
the starting window. No extra vanishing sequence is required. -/
structure SupRound (w : Readout c) (S : Sections E) (i : P) (y : E)
    (N L : ℕ) (B A : ℝ) (err e : ℕ → ℝ) where
  b : SupBatch w N L
  t : ∀ j, Traces c i j
  tail : ∀ x j, N ≤ j → b.a j * b.D x j ≤ ‖x - c.p N x‖
  f : ℕ → E → E
  base : ∀ z, f N z = 0
  target : ∀ j ∈ Ico N (N+L), ‖w.G j y‖ ≤ B
  J : ℕ → E →ₗ[ℂ] E
  insert : ∀ j, N ≤ j → ∀ z, ‖J j z‖ ≤ b.a j * ‖w.G j z‖
  disjoint : ∀ m, N+L ≤ m → ∀ (z : ℕ → E) (r : ℝ), 0 ≤ r →
    (∀ j ∈ Ico N m, ‖J j (z j)‖ ≤ r) → ‖∑ j ∈ Ico N m, J j (z j)‖ ≤ r
  step : ∀ j, N ≤ j → ∀ z : E × E,
    SupBatch.variation w f (j+1) z ≤
      max (b.a j * SupBatch.variation w f j (b.pair j z)) (SupBatch.variation w f j (rightPair c j z)) +
      (if j < N+L then (B / L) * (b.traced t).gain j z else 0) +
      (err j - err (j+1)) * SupBatch.g w (j+1) z
  raw : onBall c N J b.u f y err
    (fun j z => payment N L (fun k => (b.traced t).value k z) j)
  lift : ∀ x, ∀ᶠ m in atTop, ∃ l : Lift S m (e m) A, l.U (S.P m x) = f m (c.p m x)

theorem sup_achieved (w : Readout c) (S : Sections E) (x y : E)
    (cross : ∀ n I z, ‖w.G n (c.r n I z)‖ ≤ (c.b n - c.b (n+1)) / 2 * ‖z‖)
    (sep : ∀ᶠ n in atTop, ∀ I : Idl P, I.val i ≠ true → 4 ≤ gap c w.G x n I)
    (n L : ℕ → ℕ) (A err e : ℕ → ℝ) (B : ℝ)
    (hn : Tendsto n atTop atTop) (hL : Tendsto L atTop atTop)
    (he : Tendsto e atTop (𝓝 0)) (hb : 0 ≤ B) (dec : Antitone err)
    (herr : Tendsto err atTop (𝓝 0)) (low : ∀ j, 0 ≤ err j)
    (rounds : ∀ᶠ r in atTop, Nonempty (SupRound w S i y (n r) (L r) B (A r) err e)) :
    achieved S x y := by
  have ht : Tendsto (fun r => ‖x - c.p (n r) x‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_self,norm_zero] using
      (tendsto_const_nhds (x := x) |>.sub ((c.trunc x).comp hn)).norm
  have hg : Tendsto (fun r => B / (L r : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hL
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using h.inv_tendsto_atTop.const_mul B
  refine achieve S x y n err e A _ _ (4 * B + 1) hn herr he ht hg ?_
  have cap := herr.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [rounds,hn.eventually sep,hn.eventually (late c x),hn.eventually cap]
    with r hr hs hx hc
  obtain ⟨d⟩ := hr
  filter_upwards [d.lift x,eventually_ge_atTop (n r + L r)] with m hm hm'
  obtain ⟨l,hl⟩ := hm
  refine ⟨l,?_⟩
  rw [hl]
  refine d.b.write d.t x y cross hx.1 hs (norm_nonneg _) (d.tail x) d.f err hb dec
    (le_of_lt hc) low d.base d.target d.J d.insert hm' (d.disjoint _ hm') d.step ?_
  simpa only [payment] using d.raw.physical x hx.2

#print axioms sup_achieved
#check @sup_achieved
end OrbitClosed.Energy
