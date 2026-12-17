import OrbitEnergyTrace

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy
open OrbitRows.Splice.Geo Finset Metric
variable {P E W : Type} [SemilatticeSup P] [OrderBot P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [PseudoMetricSpace W]
  {c : Cuts P E} {w : Readout c} {N j : ℕ} {i : P} {C : ℝ}

/-- The starting head's separation persists at the end of every prefix.
`cross` controls one physical-to-chart correction. -/
theorem reach (w : Readout c) (t : Traces c i j) (h : N ≤ j) (x : E)
    (hc : 0 < C)
    (cross : ∀ m I z, ‖w.G m (c.r m I z)‖ ≤ (c.b m - c.b (m+1)) / 2 * ‖z‖)
    (budget : (c.b N - c.b j) * ‖x‖ ≤ 2*C)
    (sep : ∀ I : Idl P, I.val i ≠ true → 4 * C ≤ gap c w.G x N I)
    (H : E → W) (lower : ∀ y z, c.p N y = y → c.p N z = z →
      ‖w.G N (y-z)‖ / C ≤ 2 * dist (H y) (H z)) :
    1 ≤ minGap t.J t.nonempty (fun K y => H (c.prod N j K y))
      (fun K => H '' (c.L N K : Set E)) (c.p j x) := by
  rw [t.exact_min h]
  intro I hi y hy
  rw [c.absorb N j I h]
  have hb := (c.mixed w.G w.restrict w.small cross N j I h x).trans budget
  have hs := (gap_iff _ _ _ _ _ _).mp (sep I hi) y hy
  have ht := norm_sub_le (w.G N (c.prod N j I x - y)) (w.G N (c.prod N j I x - c.p N x))
  rw [← map_sub,sub_sub_sub_cancel_left] at ht
  have hg : 2 ≤ ‖w.G N (c.prod N j I x - y)‖ / C := by
    rw [le_div_iff₀ hc]
    linarith only [hb,hs,ht]
  linarith only [hg,lower _ _ (prod_range c h I x) (c.support N I y hy)]

/-- Each loss is measured by the displacement of the physical difference
block. The single scale change is at the starting head. -/
theorem miss_point (w : Readout c) (t : Traces c i j) (h : N ≤ j) (x u : E)
    (hu : c.p j u = u) (hc : 0 < C)
    (H : E → W) (upper : ∀ y z, c.p N y = y → c.p N z = z →
      dist (H y) (H z) ≤ 2 * (‖w.G N (y-z)‖ / C)) :
    let r := minGap t.J t.nonempty (fun K y => H (c.prod N j K y))
      (fun K => H '' (c.L N K : Set E))
    1 ≤ r (c.p j x) → 1 - fire (r u) ≤ 8 * (‖w.G j (u - c.p j x)‖ / C) := by
  intro r hx
  have hm : |r u - r (c.p j x)| ≤ 4 * (‖w.G j (u - c.p j x)‖ / C) := by
    apply min_change
    intro I _
    refine (upper _ _ (prod_range c h I u) (prod_range c h I (c.p j x))).trans ?_
    rw [← map_sub]
    have hb := c.chart_bound w.G w.restrict w.small N j I h (u-c.p j x)
    rw [map_sub (c.p j),hu,c.idem] at hb
    have hcap : 1 + (c.b N - c.b j) ≤ 2 := by
      linarith only [c.dec (Nat.zero_le N),c.cap,c.pos j]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (hb.trans (mul_le_mul_of_nonneg_right hcap (norm_nonneg _))) hc.le)
        (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have hf := (fire_lip (r u) (r (c.p j x))).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))
  rw [fire_on hx,abs_sub_comm] at hf
  exact (le_abs_self _).trans (hf.trans_eq (by ring))

variable {p a : ℝ} {L : ℕ} {s : Slots w p}

theorem finite_miss (s : Slots w p) (b : Batch s N L a) (t : ∀ j, Traces c i j)
    (h : N ≤ j) (hl : j < N+L) (x : E) (hu : c.p j (s.u j (c.p (j+1) x)) = s.u j (c.p (j+1) x))
    (cross : ∀ m I z, ‖w.G m (c.r m I z)‖ ≤ (c.b m - c.b (m+1)) / 2 * ‖z‖)
    (budget : c.b N * ‖x‖ ≤ 2) (sep : ∀ I : Idl P, I.val i ≠ true → 4 * s.C N ≤ gap c w.G x N I)
    (H : E → W) (lower : ∀ y z, c.p N y = y → c.p N z = z →
      ‖w.G N (y-z)‖ / s.C N ≤ 2 * dist (H y) (H z))
    (upper : ∀ y z, c.p N y = y → c.p N z = z →
      dist (H y) (H z) ≤ 2 * (‖w.G N (y-z)‖ / s.C N)) :
    a * (1 - fire (value (traceReader s N t H upper) j (c.p (j+1) x))) ≤ 8 * s.D x j := by
  have hc : 1 ≤ s.C N := Loss.growth s.hp s.pos s.Cpos s.Cstep (Nat.zero_le N)
  have hcost : (c.b N - c.b j) * ‖x‖ ≤ 2 * s.C N := by
    refine (mul_le_mul_of_nonneg_right (sub_le_self _ (c.pos j)) (norm_nonneg _)).trans ?_
    linarith only [budget,hc]
  have hr := reach w (t j) h x (s.Cpos _) cross hcost sep H lower
  have hm := miss_point w (t j) h x _ hu (s.Cpos N) H upper hr
  unfold Slots.D
  rw [b.fixed j h hl]
  exact (mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left
    (div_le_self (norm_nonneg _) hc) (by norm_num : (0:ℝ) ≤ 8))) b.pos.le).trans_eq (by ring)

#print axioms reach
#print axioms miss_point
#print axioms finite_miss
#check @finite_miss
end OrbitClosed.Energy
