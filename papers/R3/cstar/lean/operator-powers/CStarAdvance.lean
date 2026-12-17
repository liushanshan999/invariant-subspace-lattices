import CStarMargins
import CStarRecutStage
import CStarSimilarity

set_option autoImplicit false
noncomputable section
namespace Recut
open Filter Topology Set
open scoped CStarAlgebra
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Only scalar inequalities at finitely many powers; the output is
an ordinary preimage and need have no spectral property. -/
def FiniteLift (π : A → B) (b : B) : Prop :=
  ∀ (u : Stage π b) (δ : ℝ), u.close δ → ∀ ε : ℝ, 0 < ε →
    ∀ F : Finset (ℕ × ℝ), (∀ v ∈ F, u.bound v) →
    ∃ y : A, π y = b ∧ dist y u.x ≤ 2*δ+ε ∧ ∀ v ∈ F, ‖y^v.1‖ < v.2

theorem tiny {η ε : ℝ} (hη : 0 < η) (he : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ Real.sqrt (1+1) * (2*s) < min η (ε/2) := by
  have id0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim := (id0.const_mul 2).const_mul (Real.sqrt (1+1))
  rw [mul_zero, mul_zero] at lim
  have pos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  exact (pos.and (lim.eventually (gt_mem_nhds (lt_min hη (half_pos he))))).exists

variable [Nontrivial A] [Nontrivial B] [PartialOrder A] [StarOrderedRing A]
  [PartialOrder B] [StarOrderedRing B]

theorem advance_of_finite (π : A →⋆ₐ[ℂ] B) (b : B) (h : FiniteLift π b) :
    Advance π b := by
  classical
  intro u δ close ε he F ok
  have hr : spectralRadius ℂ b = 0 := by
    rw [← u.finish]
    exact u.rq _ (right_mem_Icc.mpr zero_le_one)
  let R := ‖u.x‖ + (2*δ+ε)
  obtain ⟨G,valid,η,hη,keep⟩ := buffer u R F ok
  obtain ⟨s,hs,ht⟩ := tiny hη he
  obtain ⟨n,hn⟩ := (shrink.eventually (gt_mem_nhds hs)).exists
  obtain ⟨d,hd⟩ := witness u n
  let H := insert (d,scale n ^ d) G
  have good (v : ℕ × ℝ) (hv : v ∈ H) : u.bound v := by
    rcases Finset.mem_insert.mp hv with rfl | m
    · exact hd
    exact valid v m
  obtain ⟨y,ey,dy,py⟩ := h u δ close _ (half_pos he) H good
  have power : ‖y ^ d‖ < s ^ d :=
    (py (d,scale n ^ d) (Finset.mem_insert_self _ _)).trans_le
      (pow_le_pow_left₀ (scale_pos n).le (le_of_lt hn) d)
  obtain ⟨w,_,dw,cw⟩ := recut_stage π b hr y ey hs hd.1 power
  have small : dist w.x y < min η (ε/2) := dw.trans_lt
    ((mul_le_mul_of_nonneg_left (show s ≤ 2*s by linarith) (Real.sqrt_nonneg _)).trans_lt ht)
  have dx : dist w.x u.x ≤ 2*δ+ε :=
    (dist_triangle _ y _).trans (by linarith only [dy,(lt_min_iff.mp small).2])
  have nx : ‖w.x‖ ≤ R := by
    unfold R
    rw [add_comm]
    exact (norm_le_norm_sub_add _ u.x).trans (add_le_add_right (by rwa [← dist_eq_norm]) _)
  have ny : ‖y‖ ≤ R := by
    unfold R
    rw [add_comm]
    exact (norm_le_norm_sub_add _ u.x).trans (add_le_add_right
      (by rw [← dist_eq_norm]; linarith only [dy,he]) _)
  have list (t : ℝ) (ht' : t ∈ Icc (0 : ℝ) 1) := keep w.x y nx ny
    (lt_min_iff.mp small).1 (fun v hv => py v (Finset.mem_insert_of_mem hv))
    (w.q t) ((cw t ht').trans_lt (lt_min_iff.mp ht).1)
  exact ⟨w,fun t h' => (cw t h').trans (((lt_min_iff.mp ht).2.trans (half_lt_self he)).le),
    dx,fun v hv => ⟨(ok v hv).1,(list 0 (left_mem_Icc.mpr zero_le_one) v hv).1,
      fun t h' => (list t h' v hv).2⟩⟩

variable {D E : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]

theorem quotient_of_finite (π : D →⋆ₙₐ[ℂ] E) (b : E)
    (hr : spectralRadius ℂ (b : E⁺¹) = 0)
    (hf : FiniteLift (Unitization.starMap π) (b : E⁺¹)) :
    ∃ a : D, π a = b ∧ spectralRadius ℂ (a : D⁺¹) = 0 ∧ ‖a‖ = ‖b‖ :=
  norm_of_advance π b hr (advance_of_finite (Unitization.starMap π) b hf)

#print axioms tiny
#print axioms advance_of_finite
#print axioms quotient_of_finite
#check @quotient_of_finite
end Recut
