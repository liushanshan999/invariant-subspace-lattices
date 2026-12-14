import JoinLimit

set_option autoImplicit false
noncomputable section
namespace JoinEmbed
open JoinLimit Module Filter Topology

private def basis : HilbertBasis ℕ ℂ H := default
private def front (n : ℕ) : Space :=
  Submodule.span ℂ (Set.range (fun i : Fin n => basis i.val))

private instance finite (n : ℕ) : FiniteDimensional ℂ (front n) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

private theorem dimension (n : ℕ) : finrank ℂ (front n) = n := by
  have h := basis.orthonormal.linearIndependent.comp (fun i : Fin n => i.val) Fin.val_injective
  exact (finrank_span_eq_card h).trans (Fintype.card_fin n)

private theorem small {m n : ℕ} (h : m ≤ n) : front m ≤ front n := by
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i.val,i.isLt.trans_le h⟩,rfl⟩

section
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private def identify : E ≃ₗᵢ[ℂ] front (finrank ℂ E) :=
  (stdOrthonormalBasis ℂ E).repr.trans
    ((stdOrthonormalBasis ℂ (front (finrank ℂ E))).reindex
      (finCongr (dimension (finrank ℂ E)))).repr.symm

private abbrev Into :=
  {e : E →ₗᵢ[ℂ] H // ∀ x, e x ∈ front (finrank ℂ E)}

private def initial : Into E :=
  ⟨(front (finrank ℂ E)).subtypeₗᵢ.comp (identify E).toLinearIsometry,
    fun x => (identify E x).property⟩

variable {E}
omit [FiniteDimensional ℂ E]

private theorem fills (e : Into E) :
    LinearMap.range e.val.toLinearMap = front (finrank ℂ E) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact e.property x
  · rw [LinearMap.finrank_range_of_inj e.val.injective,dimension]

private theorem advance (J : E →ₗᵢ[ℂ] F) (h : finrank ℂ E ≤ finrank ℂ F) (e : Into E) :
    ∃ f : Into F, ∀ x, f.val (J x) = e.val x := by
  let old : E →ₗᵢ[ℂ] front (finrank ℂ F) :=
    { toLinearMap := e.val.toLinearMap.codRestrict _ (fun x => small h (e.property x))
      norm_map' := e.val.norm_map }
  let P := identify F
  let T := (P.symm.toLinearIsometry.comp old).comp J.equivRange.symm.toLinearIsometry
  let g := P.toLinearIsometry.comp T.extend
  refine ⟨⟨(front (finrank ℂ F)).subtypeₗᵢ.comp g,fun x => (g x).property⟩,fun x => ?_⟩
  change (P (T.extend (J.equivRange x)) : H) = e.val x
  rw [T.extend_apply]
  change (P (P.symm (old (J.equivRange.symm (J.equivRange x)))) : H) = e.val x
  rw [J.equivRange.symm_apply_apply,P.apply_symm_apply]
  rfl

end

/-- Rotate the next finite prefix to agree with the preceding embedding. -/
theorem realize (K : ℕ → Type) [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℂ (K n)] [∀ n, FiniteDimensional ℂ (K n)]
    (J : ∀ n, K n →ₗᵢ[ℂ] K (n+1))
    (grow : ∀ n, finrank ℂ (K n) < finrank ℂ (K (n+1))) :
    ∃ e : ∀ n, K n →ₗᵢ[ℂ] H, (∀ n x, e (n+1) (J n x) = e n x) ∧
      ∀ x : H, ∃ u : ℕ → H, (∀ n, u n ∈ LinearMap.range (e n).toLinearMap) ∧
        Tendsto u atTop (𝓝 x) := by
  choose step agree using fun n (e : Into (K n)) => advance (J n) (grow n).le e
  let f : ∀ n, Into (K n) := Nat.rec (motive := fun n => Into (K n)) (initial (K 0)) step
  refine ⟨fun n => (f n).val,fun n => agree n (f n),fun x => ?_⟩
  refine ⟨_,?_,(basis.hasSum_repr x).tendsto_sum_nat⟩
  intro n
  rw [fills]
  have hn : n ≤ finrank ℂ (K n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (grow n))
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨⟨i,(Finset.mem_range.mp hi).trans_le hn⟩,rfl⟩)

#print axioms realize
#check @realize
end JoinEmbed
