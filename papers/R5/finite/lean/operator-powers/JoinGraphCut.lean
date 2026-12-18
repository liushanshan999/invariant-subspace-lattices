import JoinGraph

set_option autoImplicit false
noncomputable section
namespace JoinGraphCut
open JoinGraph WithLp
open scoped Classical

variable {K E σ : Type} [Fintype σ] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (X : σ → E →L[ℂ] K) (b c : σ → Prop)

private def mask (t : σ) : E →L[ℂ] K := if b t ∧ ¬ c t then X t else 0

variable [FiniteDimensional ℂ K] [FiniteDimensional ℂ E]

/-- Use the first fresh coordinate only when the cut contains U but not V. -/
def D : H K E σ →L[ℂ] K := by
  letI : FiniteDimensional ℂ (H K E σ) := JoinGraph.finite
  refine LinearMap.toContinuousLinearMap
    { toFun := fun z => z.fst - collect (mask X b c) z.snd.fst
      map_add' := ?_
      map_smul' := ?_ }
  · intro z w
    simp only [add_fst, add_snd, collect, PiLp.add_apply, map_add, Finset.sum_add_distrib,
      add_sub_add_comm]
  · intro a z
    simp only [smul_fst, smul_snd, collect, PiLp.smul_apply, map_smul,
      RingHom.id_apply, Finset.smul_sum, smul_sub]

theorem apply_D (z : H K E σ) :
    D X b c z = z.fst - ∑ t, if b t ∧ ¬ c t then X t (z.snd.fst t) else 0 := by
  change z.fst - collect (mask X b c) z.snd.fst = _
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold mask
  split <;> rfl

theorem fixed (x : K) : D X b c (pack x 0 0) = x := by
  simp [apply_D,pack]

theorem back (η : σ → ℝ) (hη : ∀ t, 0 < η t) (M : Submodule ℂ K)
    (both : ∀ t, b t → c t → ∀ x, X t x ∈ M)
    (z : H K E σ) (hx : z.fst ∈ M)
    (hu : ∀ t, ¬ b t → z.snd.fst t = 0) (hv : ∀ t, ¬ c t → z.snd.snd t = 0) :
    D X b c (G X η hη z) ∈ M := by
  rw [apply_D, G_apply]
  simp only [build, pack, toLp_fst, toLp_snd, collect, PiLp.add_apply,
    add_sub_assoc, ← Finset.sum_sub_distrib]
  refine M.add_mem hx (M.sum_mem fun t _ => ?_)
  by_cases hb : b t
  · by_cases hc : c t
    · simpa [hc] using both t hb hc (z.snd.fst t)
    · simp [hb,hc,hv t hc]
  · simp [hb,hu t hb]

theorem bound : ‖D X b c‖ ≤ 1 + ∑ t, ‖X t‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => norm_nonneg (X i))) fun z => ?_
  rw [apply_D, add_mul, one_mul, Finset.sum_mul]
  refine (norm_sub_le _ _).trans (add_le_add (WithLp.norm_fst_le _ z)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)))
  split
  · exact ((X t).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((PiLp.norm_apply_le z.snd.fst t).trans
        ((WithLp.norm_fst_le _ z.snd).trans (WithLp.norm_snd_le _ z))) (norm_nonneg _))
  · rw [norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

#print axioms apply_D
#print axioms fixed
#print axioms back
#print axioms bound
#check @back
end JoinGraphCut
