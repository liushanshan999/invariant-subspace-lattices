import CStarAnchor

set_option autoImplicit false
noncomputable section
namespace CStarRamp
open Filter Set Topology
variable {A : Type*} [CStarAlgebra A] [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

theorem ramp_bounds (a y : A) {s : ℝ} (hs : 0 ≤ s) (hy : 1 ≤ y)
    (hw : star a * y * a ≤ (s^2) • y) :
    IsNilpotent (rampMap a y) ∧ spectralRadius ℂ (rampMap a y) = 0 ∧
      dist (rampMap a y) a ≤ Real.sqrt (1+1) * s := by
  let n := ⌈‖y‖⌉₊
  have h := finite_cut a y hy hs zero_lt_one hw n (by simpa [n] using Nat.le_ceil ‖y‖)
  have hz : rampMap a y ^ (n+1) = 0 := h.1
  refine ⟨⟨_,hz⟩, ?_, by rw [dist_comm, dist_eq_norm]; exact h.2⟩
  have le := spectrum.spectralRadius_pow_le (𝕜 := ℂ) (rampMap a y) (n+1) (Nat.succ_ne_zero n)
  rw [hz,spectrum.spectralRadius_zero] at le
  by_contra e
  exact pow_ne_zero (n+1) e (le_antisymm le (zero_le _))

/-- From a prescribed cutoff to the original element, with a uniform
bound in terms of the scale and no dependence on the weight's norm. -/
theorem bridge (b v : A) (hr : spectralRadius ℂ b = 0) {s : ℝ} (hs : 0 < s)
    (hv : 1 ≤ v) (hw : star b * v * b ≤ (s^2) • v) :
    ∃ q : ℝ → A, q 0 = rampMap b v ∧ q 1 = b ∧ ContinuousOn q (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, spectralRadius ℂ (q t) = 0 ∧
        dist (q t) b ≤ Real.sqrt (1+1) * (2*s) := by
  obtain ⟨y, eq, cy, wy⟩ := anchored b v hr hs hv hw
  let r := fun t : ℝ => (2*s)*(1-t)
  have cr : Continuous r := by unfold r; fun_prop
  have pos (t : ℝ) (ht : t < 1) : 0 < r t := mul_pos (by positivity) (sub_pos.mpr ht)
  let q := fun t : ℝ => if t < 1 then rampMap b (y (r t)) else b
  have q1 : q 1 = b := if_neg (lt_irrefl _)
  have err (t : ℝ) (ht : t ≤ 1) : spectralRadius ℂ (q t) = 0 ∧
      dist (q t) b ≤ Real.sqrt (1+1) * r t := by
    rcases ht.eq_or_lt with e | h
    · rw [e,q1,dist_self]
      simp [hr,r]
    obtain ⟨hv',hw'⟩ := wy _ (pos t h)
    rw [show q t = rampMap b (y (r t)) from if_pos h]
    exact (ramp_bounds _ _ (pos t h).le hv' hw').2
  have pc : ContinuousOn q (Iio 1) := by
    have c : ContinuousOn (fun t => y (r t)) (Iio 1) :=
      cy.comp cr.continuousOn (fun t ht => pos t ht)
    exact ((rampMap_continuous b).comp c (fun t ht => (wy _ (pos t ht)).1)).congr
      fun _ ht => if_pos ht
  refine ⟨q, by simp [q,r,eq], q1, ?_, fun t ht => ⟨(err t ht.2).1,
    (err t ht.2).2.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))⟩⟩
  · intro t ht
    rcases ht.2.eq_or_lt with e | h
    · subst t
      rw [ContinuousWithinAt,q1,tendsto_iff_dist_tendsto_zero]
      have lim : Tendsto (fun t => Real.sqrt (1+1) * r t)
          (𝓝[Icc (0 : ℝ) 1] 1) (𝓝 0) := by
        simpa [r] using (continuous_const.mul cr :
          Continuous (fun t => Real.sqrt (1+1) * r t)).continuousWithinAt
            (s := Icc 0 1) (x := 1) |>.tendsto
      apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ lim
      filter_upwards [self_mem_nhdsWithin] with u hu using (err u hu.2).2
    exact (pc.continuousAt (isOpen_Iio.mem_nhds h)).continuousWithinAt
  · exact mul_le_of_le_one_right (by positivity) (sub_le_self _ ht.1)

#print axioms ramp_bounds
#print axioms bridge
end CStarRamp
