import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Algebra.Spectrum

set_option autoImplicit false
noncomputable section
namespace JoinOldBound
open Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {d : ℕ}

/-- A complementary power isolates the first nonzero coefficient of an orbit sum. -/
theorem orbit_independent (T : E →L[ℂ] E) (b : E) (ht : T^d = 0)
    (hb : (T^(d-1)) b ≠ 0) (I : Finset ℕ) (hI : ∀ e ∈ I, e < d) :
    LinearIndependent ℂ (fun e : I => (T^e.val) b) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  by_contra hj
  let s := univ.filter fun i => c i ≠ 0
  obtain ⟨i,hi,hmin⟩ := exists_min_image s (fun i => i.val)
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hne := (mem_filter.mp hi).2
  have ilt := hI i.val i.property
  have h := congrArg (fun x => (T^(d-1-i.val)) x) hc
  dsimp only at h
  rw [map_sum, map_zero, sum_eq_single_of_mem i (mem_univ _)] at h
  · rw [map_smul, ← ContinuousLinearMap.mul_apply, ← pow_add,
      Nat.sub_add_cancel (by omega)] at h
    exact (smul_ne_zero hne hb) h
  · intro k _ hk
    by_cases hz : c k = 0
    · rw [hz, zero_smul, map_zero]
    have hle := hmin k (mem_filter.mpr ⟨mem_univ _,hz⟩)
    have hdiff : k.val ≠ i.val := fun he => hk (Subtype.ext he)
    rw [map_smul, ← ContinuousLinearMap.mul_apply, ← pow_add,
      pow_eq_zero_of_le (by omega) ht, ContinuousLinearMap.zero_apply, smul_zero]

/-- The bound is chosen for the entire operator unit ball before any extension. -/
theorem uniform [FiniteDimensional ℂ E] (T : E →L[ℂ] E) (b : E) (ht : T^d = 0)
    (hb : (T^(d-1)) b ≠ 0) (I : Finset ℕ) (hI : ∀ e ∈ I, e < d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ c : ℕ → ℂ, ‖∑ e ∈ I, c e • T^e‖ ≤ 1 →
      ∀ e ∈ I, ‖c e‖ ≤ M := by
  let f : (I → ℂ) →ₗ[ℂ] E :=
    { toFun := fun x => ∑ i : I, x i • (T^i.val) b
      map_add' := by intros; simp only [Pi.add_apply, add_smul, sum_add_distrib]
      map_smul' := by
        intros
        simp only [Pi.smul_apply, RingHom.id_apply, smul_sum, smul_smul, smul_eq_mul] }
  have inj : LinearMap.ker f = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    exact funext (Fintype.linearIndependent_iff.mp (orbit_independent T b ht hb I hI) x hx)
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective inj
  let G := g.toContinuousLinearMap
  refine ⟨‖G‖ * ‖b‖, mul_nonneg (norm_nonneg _) (norm_nonneg _), fun c hc e he => ?_⟩
  let v : I → ℂ := fun i => c i.val
  let A := ∑ j ∈ I, c j • T^j
  have hv : f v = A b := by
    change (∑ i : I, c i.val • (T^i.val) b) = _
    rw [sum_coe_sort I (fun j => c j • (T^j) b)]
    simp only [A, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  have inv : G (f v) = v := LinearMap.congr_fun hg v
  have hAb : ‖A b‖ ≤ ‖b‖ :=
    (A.le_opNorm b).trans (by simpa using mul_le_mul_of_nonneg_right hc (norm_nonneg b))
  refine (norm_le_pi_norm v ⟨e,he⟩).trans ?_
  calc
    ‖v‖ = ‖G (A b)‖ := by rw [← hv, inv]
    _ ≤ ‖G‖ * ‖A b‖ := G.le_opNorm _
    _ ≤ ‖G‖ * ‖b‖ := mul_le_mul_of_nonneg_left hAb (norm_nonneg _)

#print axioms orbit_independent
#print axioms uniform
end JoinOldBound
