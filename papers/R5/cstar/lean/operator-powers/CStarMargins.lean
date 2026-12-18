import CStarRecut

set_option autoImplicit false
noncomputable section
namespace Recut
open Filter Set Topology
variable {A B : Type*} [NormedRing A] [NormedRing B] [NormedAlgebra ℂ A] [NormedAlgebra ℂ B]

def cost (R : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => cost R k * R + R^k

omit [NormedAlgebra ℂ A] in
theorem power_gap [NormOneClass A] (x y : A) {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (k : ℕ) : ‖x^k - y^k‖ ≤ cost R k * dist x y := by
  have hr := (norm_nonneg _).trans hx
  induction k with
  | zero => simp [cost]
  | succ k ih =>
    rw [pow_succ,pow_succ,show x^k*x-y^k*y = (x^k-y^k)*x+y^k*(x-y) by
      rw [sub_mul,mul_sub]; abel]
    apply (norm_add_le _ _).trans
    rw [cost,add_mul,mul_right_comm (cost R k) R]
    refine add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
    · exact mul_le_mul ih hx (norm_nonneg _) ((norm_nonneg _).trans ih)
    · rw [dist_eq_norm]
      exact mul_le_mul_of_nonneg_right ((norm_pow_le y k).trans
        (pow_le_pow_left₀ (norm_nonneg _) hy k)) (norm_nonneg _)

variable {π : A → B} {b : B}

theorem margin (u : Stage π b) {v : ℕ × ℝ} (h : u.bound v) :
    ∃ r : ℝ, r < v.2 ∧ u.bound (v.1,r) := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) ((u.cq.pow v.1).norm)
  obtain ⟨r,lo,hi⟩ := exists_between (max_lt h.2.1 (h.2.2 t ht))
  exact ⟨r,hi,h.1,(le_max_left _ _).trans_lt lo, fun s hs =>
    (hm hs).trans_lt ((le_max_right _ _).trans_lt lo)⟩

/-- A single radius works for every entry of a finite list. The
provisional element only needs to satisfy a tightened finite list. -/
theorem buffer [NormOneClass A] (u : Stage π b) (R : ℝ)
    (F : Finset (ℕ × ℝ)) (ok : ∀ v ∈ F, u.bound v) :
    ∃ G : Finset (ℕ × ℝ), (∀ v ∈ G, u.bound v) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ x y : A, ‖x‖ ≤ R → ‖y‖ ≤ R → dist x y < η →
      (∀ v ∈ G, ‖y^v.1‖ < v.2) → ∀ z : B, dist z b < η →
      ∀ v ∈ F, ‖x^v.1‖ < v.2 ∧ ‖z^v.1‖ < v.2 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,by simp,1,zero_lt_one,by simp⟩
  | @insert v F _ ih =>
    have h := ok v (Finset.mem_insert_self _ _)
    obtain ⟨r,hr,hv⟩ := margin u h
    obtain ⟨G,valid,η,he,keep⟩ := ih (fun w hw => ok w (Finset.mem_insert_of_mem hw))
    have hb : ‖b ^ v.1‖ < v.2 := by
      rw [← u.finish]
      exact h.2.2 _ (right_mem_Icc.mpr zero_le_one)
    obtain ⟨δ,hd,near⟩ := Metric.eventually_nhds_iff.mp
      ((continuousAt_id.pow v.1).norm.eventually (gt_mem_nhds hb))
    have ct : ContinuousAt (fun t : ℝ => cost R v.1 * t + r) 0 := by fun_prop
    obtain ⟨τ,ht,small⟩ := Metric.eventually_nhds_iff.mp
      (ct.eventually (gt_mem_nhds (show cost R v.1*0+r < v.2 by simpa)))
    refine ⟨insert (v.1,r) G,?_, min η (min δ τ),lt_min he (lt_min hd ht),?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | m
      · exact hv
      exact valid w m
    intro x y hx hy hdxy hh z hz w hw
    rcases Finset.mem_insert.mp hw with e | m
    · subst w
      refine ⟨?_,near ((lt_min_iff.mp (lt_min_iff.mp hz).2).1)⟩
      have hτ : dist (dist x y) (0:ℝ) < τ := by
        rw [dist_zero_right,Real.norm_of_nonneg dist_nonneg]
        exact (lt_min_iff.mp (lt_min_iff.mp hdxy).2).2
      exact (norm_le_norm_sub_add (x^v.1) (y^v.1)).trans_lt
        ((add_le_add (power_gap x y hx hy v.1)
          (hh (v.1,r) (Finset.mem_insert_self _ _)).le).trans_lt (small hτ))
    exact keep x y hx hy (lt_min_iff.mp hdxy).1
      (fun i hi => hh i (Finset.mem_insert_of_mem hi)) z (lt_min_iff.mp hz).1 w m

#print axioms power_gap
#print axioms margin
#print axioms buffer
end Recut
