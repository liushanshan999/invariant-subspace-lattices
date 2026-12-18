import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.ProdLp

set_option autoImplicit false
noncomputable section
namespace JoinGraph
open WithLp

abbrev R (E σ : Type) := PiLp 2 (fun _ : σ => E)
abbrev H (K E σ : Type) := WithLp 2 (K × WithLp 2 (R E σ × R E σ))

variable {K E σ : Type}

def pack (k : K) (u v : R E σ) : H K E σ := toLp 2 (k, toLp 2 (u, v))

private theorem ext {x y : H K E σ} (hk : x.fst = y.fst)
    (hu : x.snd.fst = y.snd.fst) (hv : x.snd.snd = y.snd.snd) : x = y :=
  Prod.ext hk (Prod.ext hu hv)

variable [Fintype σ] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

def collect (X : σ → E →L[ℂ] K) (u : R E σ) : K := ∑ i, X i (u i)

def scale (a : σ → ℂ) (v : R E σ) : R E σ := toLp 2 (fun i => a i • v i)

omit [Fintype σ] in
private theorem scale_cancel (a b : σ → ℂ) (h : ∀ i, a i * b i = 1) (v : R E σ) :
    scale a (scale b v) = v := by
  apply PiLp.ext
  intro i
  change a i • b i • v i = v i
  rw [← mul_smul, h, one_smul]

variable (X : σ → E →L[ℂ] K) (η : σ → ℝ)

def build (x : H K E σ) : H K E σ :=
  pack (x.fst + collect X x.snd.fst) (x.snd.fst + x.snd.snd)
    (scale (fun i => (η i : ℂ)) x.snd.snd)

def recover (x : H K E σ) : H K E σ :=
  let v := scale (fun i => (η i : ℂ)⁻¹) x.snd.snd
  let u := x.snd.fst - v
  pack (x.fst - collect X u) u v

variable (hη : ∀ i, 0 < η i)

include hη in
theorem recover_build (x : H K E σ) : recover X η (build X η x) = x := by
  have h := scale_cancel (fun i => (η i : ℂ)⁻¹) (fun i => (η i : ℂ))
    (fun i => inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hη i).ne')) x.snd.snd
  apply ext <;> simp only [recover, build, pack, toLp_fst, toLp_snd, h, add_sub_cancel_right]

include hη in
theorem build_recover (x : H K E σ) : build X η (recover X η x) = x := by
  have h := scale_cancel (fun i => (η i : ℂ)) (fun i => (η i : ℂ)⁻¹)
    (fun i => mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hη i).ne')) x.snd.snd
  apply ext <;> simp only [recover, build, pack, toLp_fst, toLp_snd, h, sub_add_cancel]

section Finite
variable [FiniteDimensional ℂ K] [FiniteDimensional ℂ E]

theorem finite : FiniteDimensional ℂ (H K E σ) := by
  letI : FiniteDimensional ℂ (WithLp 2 (R E σ × R E σ)) :=
    FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℂ _).toLinearMap
      (WithLp.linearEquiv 2 ℂ _).injective
  exact FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℂ _).toLinearMap
    (WithLp.linearEquiv 2 ℂ _).injective

/-- The old coordinates and all the new pairs together form a direct sum. -/
def G (hη : ∀ i, 0 < η i) : H K E σ ≃L[ℂ] H K E σ := by
  letI : FiniteDimensional ℂ (H K E σ) := finite
  refine LinearEquiv.toContinuousLinearEquiv
    { toFun := build X η
      invFun := recover X η
      left_inv := recover_build X η hη
      right_inv := build_recover X η hη
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    apply ext
    · simp only [build, pack, toLp_fst, add_fst, add_snd, collect, PiLp.add_apply,
        map_add, Finset.sum_add_distrib, add_add_add_comm]
    · simp only [build, pack, toLp_fst, toLp_snd, add_fst, add_snd, add_add_add_comm]
    · apply PiLp.ext
      exact fun i => smul_add (η i : ℂ) (x.snd.snd i) (y.snd.snd i)
  · intro a x
    apply ext
    · simp only [build, pack, toLp_fst, smul_fst, smul_snd, collect, PiLp.smul_apply,
        map_smul, RingHom.id_apply, Finset.smul_sum, smul_add]
    · simp only [build, pack, toLp_fst, toLp_snd, smul_fst, smul_snd, RingHom.id_apply, smul_add]
    · apply PiLp.ext
      exact fun i => smul_comm (η i : ℂ) a (x.snd.snd i)

theorem G_apply (x : H K E σ) : G X η hη x = build X η x := rfl

theorem G_symm (x : H K E σ) : (G X η hη).symm x = recover X η x := rfl

theorem fixed (k : K) : G X η hη (pack k 0 0) = pack k 0 0 := by
  apply ext
  · simp [G_apply, build, pack, collect]
  · simp [G_apply, build, pack]
  · apply PiLp.ext
    exact fun i => smul_zero (η i : ℂ)
end Finite

section Single
variable [DecidableEq σ]

def single (i : σ) (x : E) : R E σ := toLp 2 (Pi.single i x)

def columnU (i : σ) (x : E) : H K E σ := pack (X i x) (single i x) 0

def columnV (i : σ) (x : E) : H K E σ :=
  pack 0 (single i x) (single i ((η i : ℂ) • x))

private theorem collected (i : σ) (x : E) : collect X (single i x) = X i x := by
  rw [collect, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [single]
  · intro j _ hji
    simp [single, hji]

section
variable [FiniteDimensional ℂ K] [FiniteDimensional ℂ E]

theorem first_column (i : σ) (x : E) :
    G X η hη (pack 0 (single i x) 0) = columnU X i x := by
  apply ext
  · exact (zero_add _).trans (collected X i x)
  · exact add_zero _
  · apply PiLp.ext
    exact fun j => smul_zero (η j : ℂ)

theorem second_column (i : σ) (x : E) :
    G X η hη (pack 0 0 (single i x)) = columnV η i x := by
  apply ext
  · simp [G_apply, build, pack, collect, columnV]
  · exact zero_add _
  · apply PiLp.ext
    intro j
    change (η j : ℂ) • single i x j = single i ((η i : ℂ) • x) j
    by_cases h : j = i
    · subst j; simp [single]
    · simp [single, h]
end

/-- The residual is entirely in the second fresh coordinate. -/
theorem residual (i : σ) (x : E) :
    columnU X i x - columnV η i x - pack (X i x) 0 0 =
      pack 0 0 (-single i ((η i : ℂ) • x)) := by
  apply ext <;> simp [columnU, columnV, pack]

include hη in
theorem residual_norm (i : σ) (x : E) :
    ‖columnU X i x - columnV η i x - pack (X i x) 0 0‖ = η i * ‖x‖ := by
  rw [residual, pack, norm_toLp_snd, norm_toLp_snd, norm_neg, single,
    PiLp.norm_toLp_single, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hη i)]

include hη in
theorem approximate (i : σ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : E ≃L[ℂ] F) (j : F →ₗᵢ[ℂ] K) (hj : ∀ x, X i x = j (A x)) (y : F)
    {ε : ℝ} (he : η i * ‖A.symm.toContinuousLinearMap‖ ≤ ε) :
    ∃ x, ‖columnU X i x - columnV η i x - pack (j y) 0 0‖ ≤ ε * ‖j y‖ := by
  refine ⟨A.symm y, ?_⟩
  have hy : X i (A.symm y) = j y := by rw [hj, A.apply_symm_apply]
  rw [j.norm_map, ← hy, residual_norm X η hη]
  exact (mul_le_mul_of_nonneg_left (A.symm.toContinuousLinearMap.le_opNorm y)
    (hη i).le).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he (norm_nonneg _))
end Single

section Blocks
variable (W : K →L[ℂ] K) (Z : σ → E →L[ℂ] E)

def copies : R E σ →L[ℂ] R E σ :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : σ => E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (Z i).comp (PiLp.proj 2 (fun _ : σ => E) i))

theorem copies_apply (u : R E σ) (i : σ) : copies Z u i = Z i (u i) := rfl

theorem copies_bound {ε : ℝ} (he : 0 ≤ ε) (hz : ∀ i, ‖Z i‖ ≤ ε) : ‖copies Z‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ he fun u => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [copies_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((Z i).le_of_opNorm_le (hz i) _) 2

variable [FiniteDimensional ℂ K] [FiniteDimensional ℂ E]

def block : H K E σ →L[ℂ] H K E σ := by
  letI : FiniteDimensional ℂ (H K E σ) := finite
  refine LinearMap.toContinuousLinearMap
    { toFun := fun x => pack (W x.fst) (copies Z x.snd.fst) (copies Z x.snd.snd)
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    apply ext <;> simp [pack]
  · intro a x
    apply ext <;> simp [pack]

theorem block_apply (x : H K E σ) :
    block W Z x = pack (W x.fst) (copies Z x.snd.fst) (copies Z x.snd.snd) := rfl

theorem block_bound {ε : ℝ} (hw : ‖W‖ ≤ ε) (hz : ∀ i, ‖Z i‖ ≤ ε) : ‖block W Z‖ ≤ ε := by
  have he := (norm_nonneg W).trans hw
  have hZ := copies_bound Z he hz
  refine ContinuousLinearMap.opNorm_le_bound _ he fun x => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2, mul_pow, prod_norm_sq_eq_of_L2,
    prod_norm_sq_eq_of_L2, mul_add, mul_add, ← mul_pow, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (W.le_of_opNorm_le hw x.fst) 2)
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _)
      ((copies Z).le_of_opNorm_le hZ x.snd.fst) 2)
      (pow_le_pow_left₀ (norm_nonneg _) ((copies Z).le_of_opNorm_le hZ x.snd.snd) 2))

/-- The intertwining on each added pair holds simultaneously on the whole graph basis. -/
theorem commute (h : ∀ i x, W (X i x) = X i (Z i x)) (x : H K E σ) :
    block W Z (G X η hη x) = G X η hη (block W Z x) := by
  apply ext
  · change W (x.fst + collect X x.snd.fst) =
      W x.fst + collect X (copies Z x.snd.fst)
    simp only [collect, map_add, map_sum, h, copies_apply]
  · exact map_add (copies Z) x.snd.fst x.snd.snd
  · apply PiLp.ext
    intro i
    exact map_smul (Z i) (η i : ℂ) (x.snd.snd i)

theorem block_zero (x : H K E σ) :
    block W 0 x = pack (W x.fst) (0 : R E σ) 0 := by
  have z (u : R E σ) : copies 0 u = 0 := PiLp.ext fun _ => rfl
  rw [block_apply, z, z]

theorem norm_block_zero : ‖block W (0 : σ → E →L[ℂ] E)‖ = ‖W‖ := by
  refine le_antisymm (block_bound W _ le_rfl fun i => by simp) ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun k => ?_
  have h := (block W 0).le_opNorm (pack k (0 : R E σ) 0)
  rw [block_zero] at h
  change ‖toLp 2 (W k, (0 : WithLp 2 (R E σ × R E σ)))‖ ≤
    _ * ‖toLp 2 (k, (0 : WithLp 2 (R E σ × R E σ)))‖ at h
  rwa [norm_toLp_fst, norm_toLp_fst] at h

def zeroExtend : (K →L[ℂ] K) →ₗᵢ[ℂ] (H K E σ →L[ℂ] H K E σ) where
  toFun W := block W 0
  map_add' W V := by
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.add_apply, block_zero, block_zero, block_zero]
    apply ext <;> simp [pack]
  map_smul' a W := by
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.smul_apply, block_zero, block_zero]
    apply ext <;> simp [pack]
  norm_map' W := norm_block_zero W

theorem zeroExtend_mul (U V : K →L[ℂ] K) :
    zeroExtend (E := E) (σ := σ) (U * V) =
      zeroExtend (E := E) (σ := σ) U * zeroExtend (E := E) (σ := σ) V := by
  apply ContinuousLinearMap.ext
  intro x
  change block (U * V) 0 x = block U 0 (block V 0 x)
  rw [block_zero, block_zero, block_zero]
  rfl

theorem block_close {ε : ℝ} (he : 0 ≤ ε) (hz : ∀ i, ‖Z i‖ ≤ ε) :
    ‖block W Z - zeroExtend (E := E) (σ := σ) W‖ ≤ ε := by
  have h : block W Z - zeroExtend (E := E) (σ := σ) W = block (0 : K →L[ℂ] K) Z := by
    apply ContinuousLinearMap.ext
    intro x
    change block W Z x - block W 0 x = block 0 Z x
    rw [block_apply, block_zero, block_apply]
    apply ext <;> simp [pack]
  rw [h]
  exact block_bound 0 Z (by simpa using he) hz
end Blocks

#print axioms recover_build
#print axioms build_recover
#print axioms finite
#print axioms G_apply
#print axioms G_symm
#print axioms fixed
#print axioms first_column
#print axioms second_column
#print axioms residual
#print axioms residual_norm
#print axioms approximate
#print axioms copies_apply
#print axioms copies_bound
#print axioms block_apply
#print axioms block_bound
#print axioms commute
#print axioms block_zero
#print axioms norm_block_zero
#print axioms zeroExtend_mul
#print axioms block_close
end JoinGraph
