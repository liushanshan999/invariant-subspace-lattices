import CStarCut
import CStarInterpolate
import CStarPath
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

set_option autoImplicit false
noncomputable section
namespace CStarRamp
open Set Filter Topology Finset
variable {A : Type*} [CStarAlgebra A] [Nontrivial A]

/-- Extra terms vanish once the grid covers the spectrum. -/
theorem triangular_extend (a y : A) {n m : ℕ} (wide : ‖y‖ ≤ n) (le : n ≤ m) :
    triangular a y 1 n = triangular a y 1 m := by
  unfold triangular
  apply sum_subset (range_mono le)
  intro j _ hj
  have hi : n ≤ j := Nat.le_of_not_gt (mt mem_range.mpr hj)
  have hz : cfc (fun t : ℝ => cut 1 j t / t) y = 0 := by
    rw [← cfc_const_zero ℝ y]
    apply cfc_congr
    intro t ht
    have h : t ≤ j * (1 : ℝ) := by
      rw [mul_one]
      exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact
        (spectrum.norm_le_norm_of_mem ht).trans (wide.trans (by exact_mod_cast hi)))
    simp only [cut, max_eq_left (sub_nonpos.mpr h), min_eq_right zero_le_one, zero_div]
  rw [hz, mul_zero]

def rampMap (a y : A) : A := triangular a y 1 ⌈‖y‖⌉₊

theorem rampMap_eq (a y : A) (n : ℕ) (wide : ‖y‖ ≤ n) :
    rampMap a y = triangular a y 1 n :=
  triangular_extend a y (Nat.le_ceil _) (Nat.ceil_le.mpr wide)

variable [PartialOrder A] [StarOrderedRing A]

theorem triangular_continuous (a : A) (n : ℕ) :
    ContinuousOn (fun y => triangular a y 1 n) {y : A | 1 ≤ y ∧ ‖y‖ ≤ n} := by
  let S := {y : A | 1 ≤ y ∧ ‖y‖ ≤ n}
  have sa (y : A) (hy : y ∈ S) : IsSelfAdjoint y :=
    IsSelfAdjoint.of_nonneg (zero_le_one.trans hy.1)
  have spec (y : A) (hy : y ∈ S) : spectrum ℝ y ⊆ Icc (1 : ℝ) n := by
    intro t ht
    refine ⟨(CFC.one_le_iff (R := ℝ) y (sa y hy)).mp hy.1 t ht, (le_abs_self _).trans ?_⟩
    rw [← Real.norm_eq_abs]
    exact (spectrum.norm_le_norm_of_mem ht).trans hy.2
  have aux (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (1 : ℝ) n)) :
      ContinuousOn (fun y : A => cfc f y) S :=
    (continuousOn_cfc A isCompact_Icc f hf).mono fun y hy => ⟨sa y hy, spec y hy⟩
  unfold triangular
  apply continuousOn_finset_sum
  intro j _
  have g : ContinuousOn (fun t => cut 1 j t / t) (Icc (1 : ℝ) n) :=
    (cut_continuous 1 j).continuousOn.div continuousOn_id fun _ ht =>
      (zero_lt_one.trans_le ht.1).ne'
  exact ((continuousOn_const.sub
    (aux _ ((prev_continuous 1 j).div_const 1).continuousOn)).mul continuousOn_const).mul (aux _ g)

theorem rampMap_continuous (a : A) : ContinuousOn (rampMap a) {y : A | 1 ≤ y} := by
  intro y hy
  obtain ⟨n,hn⟩ := exists_nat_gt ‖y‖
  have ev : ∀ᶠ z in 𝓝[{z : A | 1 ≤ z}] y, ‖z‖ ≤ n :=
    (continuous_norm.continuousWithinAt.eventually (gt_mem_nhds hn)).mono fun _ h => le_of_lt h
  have h := (triangular_continuous a n y ⟨hy,hn.le⟩).mono_of_mem_nhdsWithin
    (s := {z : A | 1 ≤ z}) (by filter_upwards [self_mem_nhdsWithin,ev] with z h hz using ⟨h,hz⟩)
  exact h.congr_of_eventuallyEq (ev.mono fun z hz => rampMap_eq a z n hz) (rampMap_eq a y n hn.le)

/-- A path to the given element with locally bounded nilpotency index
on the positive half of the parameter interval. -/
theorem raw_path (a : A) (hr : spectralRadius ℂ a = 0) :
    ∃ p : ℝ → A, p 0 = a ∧ ContinuousOn p (Icc 0 1) ∧ CStarPath.LocalOrders p ∧
      ∀ t : ℝ, 0 < t → ‖a - p t‖ ≤ Real.sqrt (1+1) * t := by
  obtain ⟨y, cy, wt⟩ := continuous_weight a hr
  let p := fun t : ℝ => if 0 < t then rampMap a (y t) else a
  have p0 : p 0 = a := if_neg (lt_irrefl _)
  have spec (t : ℝ) (ht : 0 < t) (n : ℕ) (hn : ‖y t‖ ≤ n) :
      p t ^ (n+1) = 0 ∧ ‖a - p t‖ ≤ Real.sqrt (1+1) * t := by
    rw [show p t = rampMap a (y t) from if_pos ht, rampMap_eq a (y t) n hn]
    exact finite_cut a _ (wt t ht).1 ht.le zero_lt_one (wt t ht).2 n (by simpa using hn)
  have err (t : ℝ) (ht : 0 < t) : ‖a - p t‖ ≤ Real.sqrt (1+1) * t :=
    (spec t ht _ (Nat.le_ceil _)).2
  have pc : ContinuousOn p (Ioi 0) :=
    ((rampMap_continuous a).comp cy (fun t ht => (wt t ht).1)).congr
      fun t ht => if_pos ht
  refine ⟨p, p0, ?_, ?_, err⟩
  · intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      rw [ContinuousWithinAt, p0, tendsto_iff_dist_tendsto_zero]
      have lim : Tendsto (fun u : ℝ => Real.sqrt (1+1) * u)
          (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 0) := by
        simpa only [mul_zero] using
          (show ContinuousWithinAt (fun u : ℝ => Real.sqrt (1+1) * u) (Icc 0 1) 0 from
            continuousWithinAt_const.mul continuousWithinAt_id).tendsto
      apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ lim
      filter_upwards [self_mem_nhdsWithin] with u hu
      rcases hu.1.eq_or_lt with e | e
      · rw [← e, p0, dist_self, mul_zero]
      · rw [dist_comm, dist_eq_norm]
        exact err u e
    · exact (pc.continuousAt (isOpen_Ioi.mem_nhds h)).continuousWithinAt
  · intro t ht
    obtain ⟨n,hn⟩ := exists_nat_gt ‖y t‖
    have c : ContinuousWithinAt y (Ioc 0 1) t :=
      (cy t ht.1).mono fun _ hu => hu.1
    refine ⟨n+1, ?_⟩
    filter_upwards [self_mem_nhdsWithin,c.norm.eventually (gt_mem_nhds hn)] with u hu h
    exact (spec u hu.1 n (le_of_lt h)).1

#print axioms triangular_extend
#print axioms rampMap_eq
#print axioms triangular_continuous
#print axioms rampMap_continuous
#print axioms raw_path
end CStarRamp
