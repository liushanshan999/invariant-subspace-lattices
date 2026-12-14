import OrbitEdgeCost

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Layout
open Filter Topology

/-- The head cost determines u first. Every sufficiently long gap then
works, so the length can still obey any finite divisibility requirement. -/
theorem scale_then_length {ρ δ : ℝ} (hρ : 1 < ρ) (hδ : 0 < δ)
    (S P H R L V : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u * R ≤ 1 ∧
      ∀ᶠ c : ℕ in atTop,
        S * (P * (H * (u * R * L)) + P * (V / (u * ρ^(c-1)))) < δ := by
  have base : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have head : Tendsto (fun u : ℝ => S * (P * (H * (u * R * L)))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using
      (((((base.mul_const R).mul_const L).const_mul H).const_mul P).const_mul S)
  have small : Tendsto (fun u : ℝ => u * R) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (show Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const R
  have positive : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  obtain ⟨u, hu, hR, h⟩ := (positive.and
    ((small.eventually (gt_mem_nhds zero_lt_one)).and (head.eventually (gt_mem_nhds hδ)))).exists
  have pos : 0 < u := hu
  have grow : Tendsto (fun c : ℕ => u * ρ^(c-1)) atTop atTop :=
    Tendsto.const_mul_atTop pos ((tendsto_pow_atTop_atTop_of_one_lt hρ).comp
      (tendsto_sub_atTop_nat 1))
  have gap : Tendsto (fun c : ℕ => V / (u * ρ^(c-1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow
  refine ⟨u, pos, le_of_lt hR, ?_⟩
  have lim := ((gap.const_mul P).const_add (P * (H * (u * R * L)))).const_mul S
  rw [mul_zero, add_zero] at lim
  exact lim.eventually (gt_mem_nhds h)

theorem multiple_length {F : ℕ → Prop} (good : ∀ᶠ c in atTop, F c)
    (d M : ℕ) (pos : 0 < M) : ∃ c, d + 2 < c ∧ M ∣ c ∧ F c := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (good.and (eventually_gt_atTop (d+2)))
  have le : n ≤ M * n := Nat.le_mul_of_pos_left n pos
  exact ⟨M*n, (hn _ le).2, dvd_mul_right _ _, (hn _ le).1⟩

#print axioms scale_then_length
#print axioms multiple_length
end OrbitRows.Layout
