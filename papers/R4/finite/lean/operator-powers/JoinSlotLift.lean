import JoinSlots
import JoinInterpolation

set_option autoImplicit false
noncomputable section
namespace JoinSlotLift
open JoinSlots JoinInterpolation Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem diag_pow (T : E →L[ℂ] E) (a : Fin (n+1) → ℂ) (r : ℕ)
    (v : Slots E n) (k : Fin (n+1)) : (diag T a ^ r) v k = ((a k • T)^r) (v k) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', pow_succ' (a k • T), ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply, diag_apply, ih, ContinuousLinearMap.smul_apply]

private theorem eval_sum {I : Finset ℕ} (f : ℕ → Slots E n) (k : Fin (n+1)) :
    (∑ r ∈ I, f r) k = ∑ r ∈ I, f r k := by
  let p : Slots E n →L[ℂ] E := PiLp.proj 2 (fun _ : Fin (n+1) => E) k
  exact map_sum p f I

/-- Interpolate the two prescribed endpoint values, simultaneously killing all other slots. -/
theorem ideal (u target : ι → ℂ) (inj : Function.Injective u) (nz : ∀ i, u i ≠ 0)
    (i j : ι) (n : ℕ) {e : ℕ} (he : Fintype.card ι ≤ e) (T : E →L[ℂ] E) :
    (∑ r ∈ slots (Fintype.card ι), weights u target r •
      ((X n T)^(e-r) * (diag T (mask n (u i) (u j)))^r)) =
        diag (T^e) (mask n (target i) (target j)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro k
  have h : (∑ r ∈ slots (Fintype.card ι), weights u target r •
      (T^(e-r) * (mask n (u i) (u j) k • T)^r)) = mask n (target i) (target j) k • T^e := by
    unfold mask
    split
    · exact ideal_slot u target inj nz i he T
    · split
      · exact ideal_slot u target inj nz j he T
      · rw [zero_smul, zero_smul, zero_slot]
  rw [ContinuousLinearMap.sum_apply, eval_sum, diag_apply]
  have hk := congrArg (fun A : E →L[ℂ] E => A (v k)) h
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply, PiLp.smul_apply, x_pow, diag_pow] at hk ⊢
  exact hk

/-- The error factor has no dependence on the slot count, small pole, or target vector. -/
def cost (u : ι → ℂ) (I : Finset ℕ) (M : ℝ) : ℝ :=
  ∑ e ∈ I, ∑ r ∈ slots (Fintype.card ι), (M * ∑ i, ‖(cardPoly u i).coeff r‖) *
    (((e-r:ℕ):ℝ) + 2*r)

theorem multi [Nontrivial (Slots E n)] (u : ι → ℂ) (target : ℕ → ι → ℂ)
    (inj : Function.Injective u) (nz : ∀ i, u i ≠ 0) (i j : ι) (I : Finset ℕ) (T : E →L[ℂ] E)
    {W Y : Slots E n →L[ℂ] Slots E n} {τ M : ℝ} (hw : ‖W‖ ≤ 1) (hy : ‖Y‖ ≤ 1)
    (hv : ‖X n T‖ ≤ 1) (hz : ‖diag T (mask n (u i) (u j))‖ ≤ 1)
    (wv : ‖W - X n T‖ ≤ τ) (yz : ‖Y - diag T (mask n (u i) (u j))‖ ≤ 2*τ)
    {d : ℕ} (hd : 0 < d) (he : ∀ e ∈ I, Fintype.card ι ≤ e) {ε : ℂ} (hε : ε ≠ 0)
    (h : W^d = ε • Y) (hM : ∀ e ∈ I, ∀ k, ‖target e k‖ ≤ M) :
    ‖(∑ e ∈ I, lift u (target e) ε d e W) -
      ∑ e ∈ I, diag (T^e) (mask n (target e i) (target e j))‖ ≤ cost u I M * τ := by
  rw [← sum_sub_distrib, cost, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e hm => ?_)
  rw [← ideal u (target e) inj nz i j n (he e hm) T]
  exact lift_error u (target e) hw hy hv hz wv yz hd (he e hm) hε h (hM e hm)

#print axioms diag_pow
#print axioms ideal
#print axioms multi
end JoinSlotLift
