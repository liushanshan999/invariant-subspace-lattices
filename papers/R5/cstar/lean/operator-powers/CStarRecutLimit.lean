import CStarRecut

set_option autoImplicit false
noncomputable section
namespace Recut
open Filter Set Topology
variable {A B : Type*} [NormedRing A] [NormedRing B] [NormedAlgebra ℂ A] [NormedAlgebra ℂ B]
  [CompleteSpace A] [CompleteSpace B] [NormOneClass A]
variable {π : A → B} {b : B}

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem shrink : Tendsto scale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

/-- Construct one limit, retaining all initial strict constraints as
weak inequalities and adding an unbounded sequence of spectral tests. -/
theorem limit (hπ : Continuous π) (adv : Advance π b)
    (s : State π b) (hs : s.u.close (scale 0)) :
    ∃ a : A, π a = b ∧ spectralRadius ℂ a = 0 ∧ ∀ v ∈ s.list, ‖a ^ v.1‖ ≤ v.2 := by
  let S := fun n => {t : State π b // t.u.close (scale n)}
  have next (n : ℕ) (t : S n) :
      ∃ w : S (n+1), dist w.val.u.x t.val.u.x ≤ 3 * scale n ∧
        t.val.list ⊆ w.val.list ∧ ∃ d : ℕ, 0 < d ∧ (d, scale n ^ d) ∈ w.val.list := by
    obtain ⟨w,hw,hd,sub,he⟩ := step adv t.val n _ _ t.property (scale_pos (n+1))
    refine ⟨⟨w,hw⟩,hd.trans ?_,sub,he⟩
    have h := scale_pos n
    unfold scale at h ⊢
    rw [pow_succ]
    linarith
  choose f hf using next
  let u : (n : ℕ) → S n := Nat.rec (motive := S) ⟨s,hs⟩ f
  have initial : (u 0).val = s := by simp [u]
  let x := fun n => (u n).val.u.x
  have hu (n : ℕ) : dist (x n) (x (n+1)) ≤ 3 * (1/2 : ℝ)^n := by
    rw [dist_comm]
    exact (hf n (u n)).1
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) 3 (by norm_num) hu)
  have mono : Monotone (fun n => (u n).val.list) :=
    monotone_nat_of_le_succ fun n => (hf n (u n)).2.1
  have keep (n : ℕ) (v : ℕ × ℝ) (hv : v ∈ (u n).val.list) : ‖a ^ v.1‖ ≤ v.2 := by
    apply le_of_tendsto (ha.pow v.1).norm
    filter_upwards [eventually_ge_atTop n] with m hm
    have mem : v ∈ (u m).val.list := (mono hm : (u n).val.list ⊆ (u m).val.list) hv
    exact ((u m).val.valid v mem).2.1.le
  refine ⟨a,tendsto_nhds_unique ((hπ.tendsto a).comp ha) ?_,?_,fun v hv =>
    keep 0 v (by rw [initial]; exact hv)⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) ?_ shrink
    intro n
    change dist (π (u n).val.u.x) b ≤ scale n
    rw [← (u n).val.u.start]
    exact (u n).property 0 (left_mem_Icc.mpr zero_le_one)
  · apply le_antisymm _ (zero_le _)
    apply iSup₂_le
    intro z hz
    suffices z = 0 by simp [this]
    by_contra hne
    obtain ⟨n, hn⟩ := (shrink.eventually (gt_mem_nhds (norm_pos_iff.mpr hne))).exists
    obtain ⟨d, hd, mem⟩ := (hf n (u n)).2.2
    have h := (spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow a d hz)).trans
      (keep (n+1) (d, scale n ^ d) mem)
    rw [norm_pow] at h
    exact (pow_lt_pow_left₀ hn (scale_pos n).le hd.ne').not_ge h

#print axioms scale_pos
#print axioms shrink
#print axioms limit
end Recut
