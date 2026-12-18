import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Algebra.Spectrum

set_option autoImplicit false
noncomputable section
namespace JoinZero
open WithLp

abbrev Sum₂ (K R : Type) := WithLp 2 (K × R)

variable {K R : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup R] [NormedSpace ℂ R]

def block (T : K →L[ℂ] K) (S : R →L[ℂ] R) : Sum₂ K R →L[ℂ] Sum₂ K R :=
  let e := prodContinuousLinearEquiv 2 ℂ K R
  e.symm.toContinuousLinearMap.comp ((T.prodMap S).comp e.toContinuousLinearMap)

theorem block_apply (T : K →L[ℂ] K) (S : R →L[ℂ] R) (x : Sum₂ K R) :
    block T S x = toLp 2 (T x.fst, S x.snd) := rfl

theorem norm_block (T : K →L[ℂ] K) (S : R →L[ℂ] R) :
    ‖block T S‖ = max ‖T‖ ‖S‖ := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · have h := (norm_nonneg T).trans (le_max_left ‖T‖ ‖S‖)
    refine ContinuousLinearMap.opNorm_le_bound _ h fun x => ?_
    apply le_of_sq_le_sq _ (mul_nonneg h (norm_nonneg x))
    rw [prod_norm_sq_eq_of_L2, block_apply, toLp_fst, toLp_snd, mul_pow,
      prod_norm_sq_eq_of_L2, mul_add, ← mul_pow, ← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _)
      (T.le_of_opNorm_le (le_max_left _ _) x.fst) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (S.le_of_opNorm_le (le_max_right _ _) x.snd) 2)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h := (block T S).le_opNorm (toLp 2 (x,0))
    rwa [block_apply, toLp_fst, toLp_snd, map_zero, norm_toLp_fst, norm_toLp_fst] at h
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
    have h := (block T S).le_opNorm (toLp 2 (0,y))
    rwa [block_apply, toLp_fst, toLp_snd, map_zero, norm_toLp_snd, norm_toLp_snd] at h

/-- The complement receives zero. This preserves products, but need not preserve one. -/
def extend : (K →L[ℂ] K) →ₗᵢ[ℂ] (Sum₂ K R →L[ℂ] Sum₂ K R) where
  toFun T := block T 0
  map_add' T U := by
    refine ContinuousLinearMap.ext fun x => ?_
    apply Prod.ext
    · rfl
    · exact (zero_add (0 : R)).symm
  map_smul' a T := by
    refine ContinuousLinearMap.ext fun x => ?_
    apply Prod.ext
    · rfl
    · exact (smul_zero a : a • (0 : R) = 0).symm
  norm_map' T := by
    change ‖block T (0 : R →L[ℂ] R)‖ = ‖T‖
    rw [norm_block, norm_zero, max_eq_left (norm_nonneg _)]

theorem extend_apply (T : K →L[ℂ] K) (x : Sum₂ K R) :
    extend T x = toLp 2 (T x.fst, (0 : R)) := rfl

theorem extend_mul (T U : K →L[ℂ] K) :
    extend (R := R) (T * U) = extend T * extend U :=
  ContinuousLinearMap.ext fun _ => rfl

theorem perturbation (T : K →L[ℂ] K) (S : R →L[ℂ] R) :
    ‖block T S - extend T‖ = ‖S‖ := by
  have h : block T S - extend T = block 0 S := by
    refine ContinuousLinearMap.ext fun x => ?_
    exact Prod.ext (sub_self (T x.fst)) (sub_zero (S x.snd))
  rw [h, norm_block, norm_zero, max_eq_right (norm_nonneg _)]

theorem strict {T : K →L[ℂ] K} {S : R →L[ℂ] R} (ht : ‖T‖ < 1) (hs : ‖S‖ < 1) :
    ‖block T S‖ < 1 := by rw [norm_block]; exact max_lt ht hs

theorem block_pow (T : K →L[ℂ] K) (S : R →L[ℂ] R) (m : ℕ) :
    (block T S)^m = block (T^m) (S^m) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero,pow_zero]
    exact ContinuousLinearMap.ext fun _ => rfl
  | succ m ih =>
    rw [pow_succ,pow_succ,pow_succ,ih]
    exact ContinuousLinearMap.ext fun _ => rfl

theorem nil {T : K →L[ℂ] K} {S : R →L[ℂ] R} {m n : ℕ} (ht : T^m = 0)
    (hs : S^n = 0) : (block T S)^(max m n) = 0 := by
  rw [block_pow, pow_eq_zero_of_le (le_max_left _ _) ht,
    pow_eq_zero_of_le (le_max_right _ _) hs]
  exact ContinuousLinearMap.ext fun _ => rfl

#print axioms block_apply
#print axioms norm_block
#print axioms extend_apply
#print axioms extend_mul
#print axioms perturbation
#print axioms strict
#print axioms block_pow
#print axioms nil
#check @extend
end JoinZero
