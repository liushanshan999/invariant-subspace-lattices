import OrbitLaneWeights

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Finset OrbitField
variable {E J X : Type} [PseudoMetricSpace E] [DecidableEq J] [Fintype X] {m d : ℕ}
    (b : Basis (J × Fin d) ℂ (X → ℂ)) (q : Fin m → Rule J)
    (s : Finset (Fin m)) (u v : E → X → ℂ)

/-- All costs in this certificate are determined by old coordinates. -/
def Ready (A : ℝ) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ ∃ w : Fin m → E → X → ℂ, ∃ M : Fin m → ℝ,
    (∀ i, 0 ≤ M i ∧ TinyVector (w i) (M i)) ∧ (∑ i ∈ s, M i) = A ∧
    (∀ x, ∑ i ∈ s, w i x = v x) ∧ (∀ i x, v x = 0 → w i x = 0) ∧
    (∀ i ∈ s, ∀ x, w i x ∈ tail b (q i).src 0) ∧
    ∀ i ∈ s, ∀ a ∈ team (q i), ∀ x, w i x ≠ 0 → τ ≤ ‖proj b a (u x)‖

theorem prepare (hu : BoundedField u) (hv : BoundedField v)
    (src : ∀ i ∈ s, ∀ x, v x ∈ tail b (q i).src 0)
    {K : Set E} (hc : IsCompact K) (supp : ∀ x, v x ≠ 0 → x ∈ K)
    (ok : ∀ x ∈ K, ∃ i ∈ s, ∀ a ∈ team (q i), proj b a (u x) ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ Ready b q s u v A := by
  obtain ⟨τ,hτ,g,hg,one,active⟩ := weight_cover s q (fun a x => proj b a (u x))
    (fun a => field_map (proj b a) hu) hc ok
  have reg := fun i => weighted_field hv (hg i)
  unfold BoundedField at reg
  choose M hm err using reg
  refine ⟨∑ i ∈ s, M i,sum_nonneg (fun i _ => hm i),τ,hτ,fun i x => g i x • v x,M,
    fun i => ⟨hm i,err i⟩,rfl,?_,?_,?_,?_⟩
  · intro x
    by_cases h : v x = 0
    · simp [h]
    rw [← sum_smul,one x (supp x h),one_smul]
  · intro i x h
    simp only [h,smul_zero]
  · intro i hi x
    change g i x • v x ∈ tail b (q i).src 0
    rw [← Complex.coe_smul]
    exact Submodule.smul_mem _ _ (src i hi x)
  intro i _ a ha x hx
  exact active i x (fun e => hx (by simp only [e,zero_smul])) a ha

#print axioms prepare
#check @prepare
end OrbitRows.Splice.Geo
