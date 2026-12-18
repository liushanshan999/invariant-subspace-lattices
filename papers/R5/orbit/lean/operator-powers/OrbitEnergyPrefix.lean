import OrbitEnergyBridge
import OrbitGeometry
import OrbitBatchReadout

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy
open OrbitRows.Splice.Geo Finset Metric
variable {P E W : Type} [SemilatticeSup P] [OrderBot P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [PseudoMetricSpace W]
  {c : Cuts P E} {N L j : ℕ} {a p : ℝ}

/-- The correction term retains the *entire* earlier prefix product. The
chart norm of the uncorrected input is used on the right. -/
theorem chart_error (w : Readout c) (h : N ≤ j) (I : Idl P) (x : E) :
    ‖w.G N (c.prod N j I x - c.p N x)‖ ≤ (c.b N - c.b j) * ‖w.G j x‖ := by
  induction j, h using Nat.le_induction generalizing x with
  | base => simp [c.start]
  | succ j h ih =>
    have hcap : 1 + (c.b N - c.b j) ≤ 2 := by
      linarith only [c.dec (Nat.zero_le N),c.cap,c.pos j]
    have h1 := c.chart_bound w.G w.restrict w.small N j I h (c.r j I x)
    rw [c.range] at h1
    have h2 := h1.trans (mul_le_mul hcap (w.small j I x) (norm_nonneg _) (by norm_num))
    have h3 := (ih (c.p j x)).trans
      (mul_le_mul_of_nonneg_left (w.restrict j x) (sub_nonneg.mpr (c.dec h)))
    have nested (m : ℕ) (hm : N ≤ m) (v : E) : c.p N (c.p m v) = c.p N v := by
      induction m, hm using Nat.le_induction generalizing v with
      | base => exact c.idem N v
      | succ m hm hc => rw [← hc (c.p (m+1) v),c.nested,hc]
    rw [nested j h] at h3
    rw [c.next N j I h,map_add,add_sub_right_comm,map_add]
    exact (norm_add_le _ _).trans (by linarith only [h2,h3])

theorem prod_range (c : Cuts P E) (h : N ≤ j) (I : Idl P) (x : E) :
    c.p N (c.prod N j I x) = c.prod N j I x := by
  induction j, h using Nat.le_induction generalizing x with
  | base => rw [c.start,c.idem]
  | succ j h ih => rw [c.next N j I h,ih]

/-- The minimum distance estimate holds pointwise, so the bound on a
pair of inputs can keep both the read term and the paid correction. -/
theorem min_change {D I : Type} (s : Finset I) (hs : s.Nonempty) (A : I → D → W)
    (M : I → Set W) (x y : D) {B : ℝ} (h : ∀ i ∈ s, dist (A i x) (A i y) ≤ B) :
    |minGap s hs A M x - minGap s hs A M y| ≤ B := by
  have side (u v : D) (hh : ∀ i ∈ s, dist (A i u) (A i v) ≤ B) :
      minGap s hs A M u - minGap s hs A M v ≤ B := by
    obtain ⟨i,hi,eq⟩ := s.exists_mem_eq_inf' hs (fun i => infDist (A i v) (M i))
    have ht := (lipschitz_infDist_pt (M i)).dist_le_mul (A i u) (A i v)
    simp only [one_mul,Real.dist_eq,NNReal.coe_one] at ht
    unfold minGap
    rw [eq]
    exact (sub_le_sub (inf'_le (fun k => infDist (A k u) (M k)) hi) le_rfl).trans
      ((le_abs_self _).trans (ht.trans (hh i hi)))
  rw [abs_sub_le_iff]
  exact ⟨side x y h,side y x (fun i hi => by rw [dist_comm]; exact h i hi)⟩

/-- In a batch only the correction spent before this read needs to be small.
The scale C is that of its start, and the representative distance costs two. -/
theorem corrected (w : Readout c) (h : N ≤ j) {C : ℝ} (hc : 0 < C)
    (spent : c.b N - c.b j ≤ a) (s : Finset (Idl P)) (hs : s.Nonempty)
    (H : E → W) (cost : ∀ x y, c.p N x = x → c.p N y = y →
      dist (H x) (H y) ≤ 2 * (‖w.G N (x-y)‖ / C)) (M : Idl P → Set W) (x y : E) :
    let A := fun I z => H (c.prod N j I z)
    |minGap s hs A M x - minGap s hs A M y| ≤
      2 * (‖w.G N (c.p N (x-y))‖ / C + a * ‖w.G j (x-y)‖ / C) := by
  intro A
  apply min_change
  intro I _
  refine (cost _ _ (prod_range c h I x) (prod_range c h I y)).trans ?_
  rw [← map_sub,← add_div]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply div_le_div_of_nonneg_right _ hc.le
  have ht := (chart_error w h I (x-y)).trans (mul_le_mul_of_nonneg_right spent (norm_nonneg _))
  rw [map_sub (w.G N),norm_sub_rev] at ht
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl ht)

theorem normal_growth {C : ℕ → ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a)
    (hC : ∀ k, 0 < C k) (step : ∀ k, N ≤ k → k < N+L →
      C (k+1) = C k * (1+a^p)^(1/p)) (size : L * a^p ≤ 2) (h : N ≤ j) (hl : j ≤ N+L) :
    C j ≤ Real.exp 2 * C N := by
  have bound : C j ≤ (1+a^p)^(j-N) * C N := by
    induction j, h using Nat.le_induction with
    | base => simp
    | succ j h ih =>
      have hq : 1 ≤ 1 + a^p := le_add_of_nonneg_right (Real.rpow_nonneg ha p)
      have h1 := Real.rpow_le_self_of_one_le hq ((div_le_one (zero_lt_one.trans_le hp)).mpr hp)
      rw [step j h hl,show j+1-N = j-N+1 by omega,pow_succ,mul_right_comm _ _ (C N)]
      exact mul_le_mul (ih (by omega)) h1 (by positivity) (by have := hC N; positivity)
  exact bound.trans (mul_le_mul_of_nonneg_right
    (capacity (Real.rpow_nonneg ha p) size (by omega : j-N ≤ L)) (hC N).le)

#print axioms chart_error
#print axioms prod_range
#print axioms min_change
#print axioms corrected
#print axioms normal_growth
end OrbitClosed.Energy
