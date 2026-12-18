import OrbitTriBudget
import OrbitTransition

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Build
open Layout Filter Topology

/-- For every node choose the same gain, gap scale and row length.
The thresholds may also cover any finite number of old bases. -/
theorem tri_scale {J : Type} [Fintype J] (B : J → ℂ) (d N : ℕ)
    (L P : ℝ) {ρ ε : ℝ} (hr : 1 < ρ) (he : 0 < ε) :
    ∃ η g u : ℝ, 0 < η ∧ 0 < g ∧ 0 < u ∧
    Fintype.card J * ((d:ℝ) * (η+η)) ≤ ε ∧
    Fintype.card J * ((d:ℝ) * (d * (η+η))) ≤ ε ∧
    P * (g * L) ≤ η ∧ u * ρ^(d+1) ≤ 1 ∧
    (∀ a, P * ((1+g⁻¹*(1+‖B a‖)) * (u*ρ^(d+1)*L)) ≤ η) ∧
    ∃ c : ℕ, d+2 < c ∧ N < c ∧
      ∀ a, P * (heights L (g*L) ‖B a‖ d / (u*ρ^(c-1))) ≤ η := by
  have id0 : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have pos : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have a1 := (((id0.add id0).const_mul (d:ℝ)).const_mul (Fintype.card J : ℝ))
  have a2 := ((((id0.add id0).const_mul (d:ℝ)).const_mul (d:ℝ)).const_mul
    (Fintype.card J : ℝ))
  simp only [add_zero,mul_zero] at a1 a2
  obtain ⟨η,hh,h1,h2⟩ := (pos.and ((a1.eventually (gt_mem_nhds he)).and
    (a2.eventually (gt_mem_nhds he)))).exists
  have gn := (id0.mul_const L).const_mul P
  simp only [zero_mul,mul_zero] at gn
  obtain ⟨g,hg,pg⟩ := (pos.and (gn.eventually (gt_mem_nhds hh))).exists
  have un := id0.mul_const (ρ^(d+1))
  simp only [zero_mul] at un
  have all : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ a, P * ((1+g⁻¹*(1+‖B a‖)) * (u*ρ^(d+1)*L)) < η := by
    apply eventually_all.mpr
    intro a
    have h := ((un.mul_const L).const_mul (1+g⁻¹*(1+‖B a‖))).const_mul P
    simp only [zero_mul,mul_zero] at h
    exact h.eventually (gt_mem_nhds hh)
  obtain ⟨u,hu,us,head⟩ := (pos.and ((un.eventually (gt_mem_nhds zero_lt_one)).and all)).exists
  have grow : Tendsto (fun c : ℕ => u * ρ^(c-1)) atTop atTop :=
    Tendsto.const_mul_atTop hu ((tendsto_pow_atTop_atTop_of_one_lt hr).comp
      (tendsto_sub_atTop_nat 1))
  have late : ∀ᶠ c : ℕ in atTop, ∀ a, P * (heights L (g*L) ‖B a‖ d / (u*ρ^(c-1))) < η := by
    apply eventually_all.mpr
    intro a
    have gap : Tendsto (fun c : ℕ => heights L (g*L) ‖B a‖ d / (u*ρ^(c-1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop grow
    have lim := gap.const_mul P
    rw [mul_zero] at lim
    exact lim.eventually (gt_mem_nhds hh)
  obtain ⟨c,hc,hn,ok⟩ := ((eventually_gt_atTop (d+2)).and ((eventually_gt_atTop N).and late)).exists
  exact ⟨η,g,u,hh,hg,hu,le_of_lt h1,le_of_lt h2,le_of_lt pg,le_of_lt us,
    fun a => (head a).le,c,hc,hn,fun a => (ok a).le⟩

#print axioms tri_scale
end OrbitRows.Build
