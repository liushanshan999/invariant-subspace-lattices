import CStarBridge
import CStarRecutStart

set_option autoImplicit false
noncomputable section
namespace Recut
open CStarRamp Set
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
  [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
  [Nontrivial A] [Nontrivial B]

omit [Nontrivial A] in
theorem gram_of_small (y : A) {s : ℝ} (hs : 0 < s) {d : ℕ} (hd : 0 < d)
    (hp : ‖y ^ d‖ < s ^ d) :
    ∃ v : A, 1 ≤ v ∧ star y * v * y ≤ (s^2) • v := by
  have small : ‖(s⁻¹ • y) ^ d‖ ≤ 1 := by
    rw [smul_pow,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (s⁻¹)^d),
      inv_pow,inv_mul_le_iff₀ (pow_pos hs d),mul_one]
    exact hp.le
  obtain ⟨hv,hw⟩ := gram_bounds _ d hd small
  refine ⟨_,hv,?_⟩
  have h := smul_le_smul_of_nonneg_left hw (sq_nonneg s)
  rwa [star_smul, star_trivial, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_smul, mul_assoc (s^2), ← sq, ← mul_pow, mul_inv_cancel₀ hs.ne',
    one_pow, one_smul] at h

theorem recut_stage (π : A →⋆ₐ[ℂ] B) (b : B) (hr : spectralRadius ℂ b = 0)
    (y : A) (he : π y = b) {s : ℝ} (hs : 0 < s) {d : ℕ} (hd : 0 < d)
    (hp : ‖y ^ d‖ < s ^ d) :
    ∃ w : Stage π b, IsNilpotent w.x ∧ dist w.x y ≤ Real.sqrt (1+1) * s ∧
      w.close (Real.sqrt (1+1) * (2*s)) := by
  obtain ⟨v,hv,hw⟩ := gram_of_small y hs hd hp
  obtain ⟨nil,r,err⟩ := ramp_bounds y v hs.le hv hw
  obtain ⟨hv',hw'⟩ := weight_map π hv hw
  rw [he] at hw'
  obtain ⟨q,h0,h1,cq,rq⟩ := bridge b (π v) hr hs hv' hw'
  have start : q 0 = π (rampMap y v) := by rw [rampMap_map π y v hv,he,h0]
  exact ⟨⟨rampMap y v,q,start,h1,r,cq,fun t ht => (rq t ht).1⟩,
    nil,err,fun t ht => (rq t ht).2⟩

#print axioms gram_of_small
#print axioms recut_stage
end Recut
