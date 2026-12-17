import OrbitEnergyLate

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy
open Finset Filter Topology OrbitLimit
variable {P E W : Type} [SemilatticeSup P] [OrderBot P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [PseudoMetricSpace W]
  {c : Cuts P E} {w : Readout c} {i : P} {p : ℝ}

/-- Data of one finite-p round. No input vector or separation condition
is used to choose the field. The lift is allowed to depend on its input. -/
structure Round (s : Slots w p) (S : Sections E) (i : P) (y : E)
    (N L : ℕ) (a B A : ℝ) (err e : ℕ → ℝ) (W : Type) [PseudoMetricSpace W] where
  batch : Batch s N L a
  t : ∀ j, Traces c i j
  H : E → W
  lower : ∀ y z, c.p N y = y → c.p N z = z → ‖w.G N (y-z)‖ / s.C N ≤ 2 * dist (H y) (H z)
  upper : ∀ y z, c.p N y = y → c.p N z = z → dist (H y) (H z) ≤ 2 * (‖w.G N (y-z)‖ / s.C N)
  f : ℕ → E → E
  base : ∀ z, f N z = 0
  target : ∀ j ∈ Ico N (N+L), ‖w.G j y‖ ≤ B * s.C j
  J : ℕ → E →ₗ[ℂ] E
  insert : ∀ j, N ≤ j → ∀ z, ‖J j z‖ ≤ s.a j * ‖w.G j z‖
  disjoint : ∀ m, N+L ≤ m → ∀ z : ℕ → E, ‖∑ j ∈ Ico N m, J j (z j)‖ ^ p ≤
    ∑ j ∈ Ico N m, ‖J j (z j)‖ ^ p
  step : ∀ j, N ≤ j → ∀ z : E × E,
    variation s f (j+1) z ≤
      mix p (s.a j ^ p) (variation s f j (leftPair s j z)) (variation s f j (rightPair c j z)) +
      (if j < N+L then (B / L) * gain (traceReader s N t H upper) j z else 0) +
      (err j - err (j+1)) * gauge s (j+1) z
  raw : onBall c N J s.u f y err
    (fun j z => payment N L (fun k => value (traceReader s N t H upper) k z) j)
  lift : ∀ x, ∀ᶠ m in atTop, ∃ l : Lift S m (e m) A, l.U (S.P m x) = f m (c.p m x)

theorem finite_achieved (s : Slots w p) (S : Sections E) (x y : E)
    (hu : ∀ j z, c.p j (s.u j z) = s.u j z)
    (cross : ∀ n I z, ‖w.G n (c.r n I z)‖ ≤ (c.b n - c.b (n+1)) / 2 * ‖z‖)
    (sep : ∀ᶠ n in atTop, ∀ I : Idl P, I.val i ≠ true → 4 * s.C n ≤ gap c w.G x n I)
    (n L : ℕ → ℕ) (a A err e : ℕ → ℝ) (B : ℝ)
    (hn : Tendsto n atTop atTop) (ha : Tendsto (fun r => a r * s.C (n r)) atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0)) (hb : 0 ≤ B) (dec : Antitone err)
    (herr : Tendsto err atTop (𝓝 0)) (low : ∀ j, 0 ≤ err j)
    (rounds : ∀ᶠ r in atTop, Nonempty (Round s S i y (n r) (L r) (a r) B (A r) err e W)) :
    achieved S x y := by
  have ht := (blockTail_zero (D := s.D x) s.hp (s.disjoint x)).comp hn
  have hg : Tendsto (fun r => B * Real.exp 2 * (a r * s.C (n r))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha.const_mul (B * Real.exp 2)
  refine achieve S x y n err e A _ _ (8 * Real.exp 2 * B + 1) hn herr he ht hg ?_
  have cap := herr.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [rounds,hn.eventually sep,hn.eventually (late c x),hn.eventually cap]
    with r hr hs hx hc
  obtain ⟨b⟩ := hr
  filter_upwards [b.lift x,eventually_ge_atTop (n r + L r)] with m hm hm'
  obtain ⟨l,hl⟩ := hm
  refine ⟨l,?_⟩
  rw [hl]
  refine finite_write s b.batch b.t x y (fun j _ _ => hu j) cross hx.1 hs b.H b.lower b.upper
    b.f err hb dec (le_of_lt hc) low b.base b.target b.J b.insert hm' (b.disjoint _ hm') b.step ?_
  simpa only [payment] using b.raw.physical x hx.2

#print axioms finite_achieved
#check @finite_achieved
end OrbitClosed.Energy
