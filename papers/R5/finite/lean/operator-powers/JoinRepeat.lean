import JoinStep

set_option autoImplicit false
noncomputable section
namespace JoinLayer
open JoinSlots JoinGlue JoinColourLift JoinEnds JoinCycle

variable {ι : Type} [Fintype ι] {F : ι → Type}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] {d n : ℕ}

namespace Layer
variable (p : Layer F K d)

theorem powers_inc (i : ι) (j : ℕ) (x : F i) :
    (p.S^j) (p.inc i x) = p.inc i (((p.T i)^j) x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', pow_succ' (p.T i), ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply, ih, p.act]

theorem nilpotent : p.S^d = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.zero_apply, ← p.total x, map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [powers_inc, p.nil, ContinuousLinearMap.zero_apply, map_zero]

/-- Truncation is only for membership. The original representative still pays for limit drift. -/
theorem polynomial (J : Finset ℕ) (hJ : ∀ j ∈ J, B ι ≤ j) (c : ℕ → ℂ)
    (hball : ‖∑ j ∈ J, c j • p.S^j‖ ≤ 1) : p.Allowed (∑ j ∈ J, c j • p.S^j) := by
  refine ⟨hball,fun _ j => if j ∈ J then c j else 0,?_⟩
  intro i x
  have heq : (∑ j ∈ powers ι d, (if j ∈ J then c j else 0) • (p.T i)^j) =
      ∑ j ∈ J, c j • (p.T i)^j := by
    simp only [ite_smul, zero_smul, ← Finset.sum_filter]
    apply Finset.sum_subset (fun j hj => (Finset.mem_filter.mp hj).2)
    intro j hj h
    have hle : d ≤ j := le_of_not_gt fun hlt =>
      h (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hJ j hj,hlt⟩,hj⟩)
    rw [pow_eq_zero_of_le hle (p.nil i), smul_zero]
  rw [heq]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum,
    map_smul, powers_inc]

variable [∀ i, FiniteDimensional ℂ (F i)]
variable {p} {W : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n} {γ δ : ℝ}

def Lifted.next (h : p.Lifted W γ δ) :
    Layer (fun i => Slots (F i) n) (Slots K n) (d*(n+1)) where
  inc i := rep n (p.inc i)
  proj i := rep n (p.proj i)
  iso i x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [rep_apply, p.iso]
  total := rep_sum p.inc p.proj p.total
  same i x := PiLp.ext fun j => p.same i (x j)
  diff i l hil x := PiLp.ext fun j => p.diff i l hil (x j)
  T := W
  S := p.assembled W
  act i x := (glue_inc p.inc p.proj p.same p.diff W i x).symm
  strict := h.strict
  dim i := slots_dim n (p.dim i)
  large := p.large.trans_le (Nat.le_mul_of_pos_right d (Nat.succ_pos _))
  nil i := by
    obtain ⟨_,_,_,_,_,hw⟩ := h.chain
    exact (hw i).nil
  b i := first n (p.b i)
  long i := by
    obtain ⟨_,_,_,_,_,hw⟩ := h.chain
    exact (hw i).long

theorem Lifted.reuse (h : p.Lifted W γ δ) :
    ∃ J : Finset ℕ, (∀ j ∈ J, B ι ≤ j) ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ U, p.Allowed U → ∀ V, p.Allowed V → ∃ c : ℕ → ℂ,
        (∑ j ∈ J, ‖c j‖ * (j:ℝ)) ≤ C ∧
        h.next.Allowed (∑ j ∈ J, c j • h.next.S^j) ∧
        ‖(∑ j ∈ J, c j • h.next.S^j) - delta n U V‖ < δ := by
  obtain ⟨J,hJ,C,hC,hfit⟩ := h.fit
  refine ⟨J,hJ,C,hC,?_⟩
  intro U hU V hV
  obtain ⟨c,hc,hball,herr⟩ := hfit U hU V hV
  exact ⟨c,hc,h.next.polynomial J hJ c hball,herr⟩

end Layer
#print axioms Layer.powers_inc
#print axioms Layer.nilpotent
#print axioms Layer.polynomial
#print axioms Layer.Lifted.reuse
end JoinLayer
