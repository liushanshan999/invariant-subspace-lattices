import JoinRepeat
import Mathlib.RingTheory.Adjoin.Polynomial

set_option autoImplicit false
noncomputable section
namespace JoinDetect
open JoinSlots JoinLayer JoinColourLift

variable {ι : Type} [Fintype ι] {F : ι → Type}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] {d n : ℕ}

theorem expand {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (ht : T^d = 0) (Q : E →L[ℂ] E)
    (hq : Q ∈ Algebra.adjoin ℂ ({T} : Set (E →L[ℂ] E))) (m : ℕ) :
    ∃ c : ℕ → ℂ, (∑ j ∈ Finset.Ico m d, c j • T^j) = Q * T^m := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hq
  obtain ⟨q,rfl⟩ := hq
  let N := d + q.natDegree + 1
  refine ⟨fun j => q.coeff (j-m),?_⟩
  change _ = Polynomial.aeval T q * T^m
  rw [Polynomial.aeval_eq_sum_range' (show q.natDegree < N by unfold N; omega),
    Finset.sum_mul]
  have hs : Finset.Ico m d ⊆ Finset.Ico m (N+m) := by
    intro j hj
    obtain ⟨hm,hd⟩ := Finset.mem_Ico.mp hj
    exact Finset.mem_Ico.mpr ⟨hm,by unfold N; omega⟩
  rw [Finset.sum_subset hs (by
    intro j hj hn
    have hle : d ≤ j := le_of_not_gt fun hlt =>
      hn (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,hlt⟩)
    rw [pow_eq_zero_of_le hle ht, smul_zero])]
  symm
  refine Finset.sum_bij' (fun j _ => j+m) (fun j _ => j-m) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    change j+m ∈ Finset.Ico m (N+m)
    exact Finset.mem_Ico.mpr ⟨by omega,Nat.add_lt_add_right (Finset.mem_range.mp hj) _⟩
  · intro j hj
    change j-m ∈ Finset.range N
    obtain ⟨hj1,hj2⟩ := Finset.mem_Ico.mp hj
    exact Finset.mem_range.mpr (by omega)
  · intro j _; exact Nat.add_sub_cancel _ _
  · intro j hj; exact Nat.sub_add_cancel (Finset.mem_Ico.mp hj).1
  · intro j _
    dsimp only
    rw [Nat.add_sub_cancel, smul_mul_assoc, pow_add]

theorem isolate (p : Layer F K d) (i : ι) (Q : F i →L[ℂ] F i)
    (hq : Q ∈ Algebra.adjoin ℂ ({p.T i} : Set (F i →L[ℂ] F i))) :
    ∃ r : ℝ, 0 < r ∧ p.Allowed ((r:ℂ) •
      (p.inc i).comp ((Q * (p.T i)^(B ι)).comp (p.proj i))) := by
  classical
  let A := (p.inc i).comp ((Q * (p.T i)^(B ι)).comp (p.proj i))
  obtain ⟨r,hr,hsmall⟩ := exists_pos_mul_lt (show (0:ℝ) < 1 by norm_num) ‖A‖
  obtain ⟨c,hc⟩ := expand (p.T i) (p.nil i) Q hq (B ι)
  refine ⟨r,hr,?_,fun k j => if k = i then (r:ℂ) * c j else 0,?_⟩
  · change ‖(r:ℂ) • A‖ ≤ 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_comm]
    exact hsmall.le
  · intro k x
    by_cases hk : k = i
    · subst k
      simp only [ite_true, mul_smul, ← Finset.smul_sum, Layer.powers, hc,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, p.same, map_smul]
    · simp [hk, p.diff i k (Ne.symm hk)]

theorem reach (p : Layer F K d) [∀ i, FiniteDimensional ℂ (F i)]
    {γ δ : ℝ} {W : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n}
    (h : p.Lifted W γ δ) (i : ι) (x : Slots K n) (hx : p.proj i (x 0) ≠ 0) (z : F i) :
    ∃ A, h.next.Allowed A ∧ ∃ r : ℝ, 0 < r ∧ A x = (r:ℂ) • last n (p.inc i z) := by
  obtain ⟨_,_,_,_,_,hw⟩ := h.chain
  obtain ⟨Q,hQ,hz⟩ := (hw i).reach _ h.len (h.next.proj i x) hx z
  obtain ⟨r,hr,ha⟩ := isolate h.next i Q hQ
  refine ⟨_,ha,r,hr,?_⟩
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply]
  change (r:ℂ) • JoinGlue.rep n (p.inc i) (Q ((W i ^ B ι) (h.next.proj i x))) = _
  rw [hz]
  congr 1
  apply PiLp.ext
  intro j
  rw [JoinGlue.rep_apply]
  change p.inc i (if j = Fin.last n then z else 0) = if j = Fin.last n then p.inc i z else 0
  split <;> simp

#print axioms expand
#print axioms isolate
#print axioms reach
end JoinDetect
