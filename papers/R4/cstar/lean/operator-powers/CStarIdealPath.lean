import CStarNormalize

set_option autoImplicit false
noncomputable section
namespace CStarRamp
open Set Filter Topology
open scoped CStarAlgebra

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Orders are expressed by products of n+1 factors in the original
algebra. The parameter zero need not have a finite order. -/
def IdealOrders (p : ℝ → A) : Prop :=
  ∀ x ∈ Ioc (0 : ℝ) 1, ∃ n : ℕ, ∀ᶠ t in 𝓝[Ioc (0 : ℝ) 1] x, positivePower (p t) n = 0

theorem power_norm (a : A) (n : ℕ) :
    ‖positivePower a n‖ = ‖(a : A⁺¹) ^ (n+1)‖ := by
  rw [← positivePower_inr, Unitization.norm_inr]

/-- A single norm-continuous path inside any complex C*-algebra,
simultaneously bounded by the prescribed initial power norms. -/
theorem ideal_path (a : A) (hr : spectralRadius ℂ (a : A⁺¹) = 0) (K : ℕ) :
    ∃ p : ℝ → A, p 0 = a ∧ ContinuousOn p (Icc 0 1) ∧ IdealOrders p ∧
      ∀ n : ℕ, n < K → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖positivePower (p t) n‖ ≤ ‖positivePower a n‖ := by
  obtain ⟨q, hq, cq, oq, pw⟩ := power_path (a : A⁺¹) hr K
  let p := fun t => (q t).snd
  have eq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (p t : A⁺¹) = q t := by
    rcases ht.1.eq_or_lt with e | h
    · subst t
      simp only [p, hq]
      rfl
    obtain ⟨d, _, hd⟩ := CStarPath.segment_order oq h ht.2
    obtain ⟨b, hb, _, _⟩ := nilpotent_pullback (q t) ⟨d, hd _ ⟨le_rfl,le_rfl⟩⟩
    unfold p
    rw [← hb]
    rfl
  refine ⟨p, Unitization.inr_injective (R := ℂ) ((eq 0 (left_mem_Icc.mpr zero_le_one)).trans hq),
    ?_, ?_, ?_⟩
  · apply (Unitization.isometry_inr (𝕜 := ℂ) (A := A)).isEmbedding.isInducing.continuousOn_iff.mpr
    exact cq.congr eq
  · intro x hx
    obtain ⟨d, hd⟩ := oq x hx
    refine ⟨d, ?_⟩
    filter_upwards [self_mem_nhdsWithin,hd] with t ht h
    apply Unitization.inr_injective (R := ℂ)
    rw [positivePower_inr, eq t ⟨ht.1.le,ht.2⟩, pow_succ, h, zero_mul, Unitization.inr_zero]
  · intro n hn t ht
    rw [power_norm, power_norm, eq t ht]
    exact pw (n+1) (Nat.succ_pos _) hn t ht

#print axioms power_norm
#print axioms ideal_path
#check @ideal_path
end CStarRamp
