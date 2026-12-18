import JoinLayer
import JoinSplice

set_option autoImplicit false
noncomputable section
namespace JoinRechain
open JoinLayer JoinColourLift JoinGlue Module Finset

variable {ι : Type} [Fintype ι] {F : ι → Type}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
  {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] {d : ℕ}

/-- The geometry of a layer, before the nilpotent blocks are joined. -/
structure Decomp (F : ι → Type) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K] (d : ℕ) where
  inc : ∀ i, F i →L[ℂ] K
  proj : ∀ i, K →L[ℂ] F i
  iso : ∀ i x, ‖inc i x‖ = ‖x‖
  total : ∀ x, ∑ i, inc i (proj i x) = x
  same : ∀ i x, proj i (inc i x) = x
  diff : ∀ i j, i ≠ j → ∀ x, proj i (inc j x) = 0
  dim : ∀ i, finrank ℂ (F i) = d
  large : B ι < d

namespace Decomp
variable (p : Decomp F K d)

def assemble (A : ∀ i, F i →L[ℂ] F i) : K →L[ℂ] K :=
  ∑ i, (p.inc i).comp ((A i).comp (p.proj i))

theorem on_colour (A : ∀ i, F i →L[ℂ] F i) (i : ι) (x : F i) :
    p.inc i (A i x) = p.assemble A (p.inc i x) := by
  rw [assemble, ContinuousLinearMap.sum_apply, sum_eq_single_of_mem i (mem_univ _)]
  · simp only [ContinuousLinearMap.comp_apply, p.same]
  · intro j _ hji
    simp only [ContinuousLinearMap.comp_apply, p.diff j i hji, map_zero]

theorem bound (A V : ∀ i, F i →L[ℂ] F i) {τ : ℝ} (h : ∀ i, ‖A i - V i‖ ≤ τ) :
    ‖p.assemble A - p.assemble V‖ ≤ factor p.inc p.proj * τ := by
  rw [assemble, assemble, ← sum_sub_distrib, factor, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp,
    mul_right_comm ‖p.inc i‖, mul_assoc]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))

variable [∀ i, FiniteDimensional ℂ (F i)]

/-- Choose the link size only after the norms of the oblique projections are known. -/
theorem perturb (T : K →L[ℂ] K) (V : ∀ i, F i →L[ℂ] F i)
    (ht : ‖T‖ < 1) (act : ∀ i x, p.inc i (V i x) = T (p.inc i x))
    (hn : ∀ i, IsNilpotent (V i)) {ε : ℝ} (he : 0 < ε) :
    ∃ q : Layer F K d, q.inc = p.inc ∧ q.proj = p.proj ∧ ‖q.S - T‖ < ε := by
  obtain ⟨τ,hτ,hsmall⟩ := exists_pos_mul_lt (lt_min he (sub_pos.mpr ht)) (factor p.inc p.proj)
  choose A ha hnA hb using fun i =>
    JoinSplice.splice (V i) (p.dim i) (Nat.zero_lt_of_lt p.large) (hn i) hτ
  choose b hlong using hb
  have old : p.assemble V = T := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [assemble, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
      act, ← map_sum, p.total]
  have err := (p.bound A V (fun i => (ha i).le)).trans_lt hsmall
  rw [old,lt_min_iff] at err
  have strict : ‖p.assemble A‖ < 1 := by
    have h := norm_add_le (p.assemble A - T) T
    rw [sub_add_cancel] at h
    exact h.trans_lt (lt_sub_iff_add_lt.mp err.2)
  exact ⟨⟨p.inc,p.proj,p.iso,p.total,p.same,p.diff,A,p.assemble A,p.on_colour A,
    strict,p.dim,p.large,hnA,b,hlong⟩,rfl,rfl,err.1⟩

/-- Global nilpotence and invariance of the colour ranges suffice. -/
theorem rechain (T : K →L[ℂ] K) (ht : ‖T‖ < 1) (hn : IsNilpotent T)
    (stable : ∀ i, JoinLimit.Invariant T (LinearMap.range (p.inc i).toLinearMap))
    {ε : ℝ} (he : 0 < ε) :
    ∃ q : Layer F K d, q.inc = p.inc ∧ q.proj = p.proj ∧ ‖q.S - T‖ < ε := by
  let V := fun i => (p.proj i).comp (T.comp (p.inc i))
  have act (i : ι) (x : F i) : p.inc i (V i x) = T (p.inc i x) := by
    obtain ⟨y,hy⟩ := stable i (p.inc i x) ⟨x,rfl⟩
    change p.inc i y = T (p.inc i x) at hy
    change p.inc i (p.proj i (T (p.inc i x))) = _
    rw [← hy,p.same]
  refine p.perturb T V ht act (fun i => ?_) he
  obtain ⟨k,hk⟩ := hn
  refine ⟨k,ContinuousLinearMap.ext fun x => ?_⟩
  have iter (m : ℕ) : p.inc i ((V i ^ m) x) = (T^m) (p.inc i x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',pow_succ' T,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
        act,ih]
  have h := congrArg (p.proj i) (iter k)
  rwa [p.same,hk,ContinuousLinearMap.zero_apply,map_zero] at h

end Decomp
#print axioms Decomp.on_colour
#print axioms Decomp.bound
#print axioms Decomp.perturb
#print axioms Decomp.rechain
#check @Decomp.rechain
end JoinRechain
