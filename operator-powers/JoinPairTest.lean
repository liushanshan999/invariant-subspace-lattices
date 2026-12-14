import JoinDetect

set_option autoImplicit false
noncomputable section
namespace JoinPairTest
open JoinSlots JoinLayer
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] {F : ι → Type}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d n : ℕ}

theorem last_pair (v : K) (y : Slots K n) :
    ⟪last n v,y⟫_ℂ = ⟪v,y (Fin.last n)⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
  · change ⟪if Fin.last n = Fin.last n then v else 0,y (Fin.last n)⟫_ℂ = _
    rw [if_pos rfl]
  · intro j _ hj
    change ⟪if j = Fin.last n then v else 0,y j⟫_ℂ = 0
    rw [if_neg hj, inner_zero_left]

/-- E is the old subspace that must be avoided; no orthogonality of the direct sum is used. -/
theorem missing (p : Layer F K d) (E : Submodule ℂ K) (x : K) (hx : x ∉ E) :
    ∃ i, ¬ (∀ z, p.inc i z ∈ E) ∧ p.proj i x ≠ 0 := by
  by_contra! h
  apply hx
  rw [← p.total x]
  refine E.sum_mem fun i _ => ?_
  by_cases hi : ∀ z, p.inc i z ∈ E
  · exact hi _
  · have hz := h i (not_forall.mp hi)
    rw [hz,map_zero]
    exact E.zero_mem

theorem positive (p : Layer F K d) [∀ i, FiniteDimensional ℂ (F i)]
    {γ δ : ℝ} {W : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n}
    (h : p.Lifted W γ δ) (E : Submodule ℂ K) (x y : Slots K n) (hx : x 0 ∉ E)
    (hy : ∀ i, ¬ (∀ z, p.inc i z ∈ E) → ∃ z, ⟪p.inc i z,y (Fin.last n)⟫_ℂ ≠ 0) :
    ∃ A, h.next.Allowed A ∧ 0 < (⟪A x,y⟫_ℂ).re := by
  obtain ⟨i,hi,hi0⟩ := missing p E (x 0) hx
  obtain ⟨z,hz⟩ := hy i hi
  let a := ⟪p.inc i z,y (Fin.last n)⟫_ℂ
  obtain ⟨A,ha,r,hr,heq⟩ := JoinDetect.reach p h i x hi0 (a • z)
  refine ⟨A,ha,?_⟩
  rw [heq,inner_smul_left,last_pair,map_smul,inner_smul_left,Complex.conj_ofReal]
  change 0 < ((r:ℂ) * (starRingEnd ℂ a * a)).re
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos hr (Complex.normSq_pos.mpr hz)

#print axioms last_pair
#print axioms missing
#print axioms positive
end JoinPairTest
