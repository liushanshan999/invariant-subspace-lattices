import OrbitSpliceGeoWrite
import OrbitGeoAction

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build OrbitInsert
variable {J X E : Type} [DecidableEq J] [DecidableEq X] [AddCommGroup E] [Module ℂ E]
    {d H m l : ℕ} (b : Basis (J × Fin d) ℂ (X → ℂ)) (len : H+l = d)
    (q : Fin m → Rule J) (s t η : ℂ)
    {A : Op X} (ha : Extends b A) (F : (X → ℂ) →ₗ[ℂ] E)
    (k : ℕ) (hk : k ≤ H) (prev : ∀ a, ∀ v ∈ tail b a 0, F ((A^k) v) = 0)

include ha hk prev in
theorem star_unread (a : J) (r : Fin m) (i : Fin l) :
    (F.comp (crop X _)) (star b len q s t η a r i) = 0 := by
  let U := F.comp (crop X (Slots J m l))
  have kill (j : J) : U (cell X j r i) = 0 := by
    have zero : crop X _ (cell X j r i) = 0 := by
      funext x
      simp [crop,cell,unitCol]
    rw [show U (cell X j r i) = F (crop X _ (cell X j r i)) from rfl,zero,map_zero]
  change U (star b len q s t η a r i) = _
  rw [star]
  split
  · rw [map_sub,map_add,map_smul,kill,smul_zero,add_zero,map_sum,
      Finset.sum_eq_zero (fun j _ => kill j),sub_zero]
    have hv := tail_mono b (q r).src hk (piece_mem b len s t (q r).src i)
    rw [← zero_add k,← tail_map b A ha] at hv
    obtain ⟨v,hm,eq⟩ := hv
    change F (piece b len s t (q r).src i) = 0
    rw [← eq]
    exact prev _ _ hm
  exact kill _

include ha hk prev in
/-- Whatever the interleaving weights, if the suffix begins at depth H
the enlarged reader still vanishes on all k-step images, including the
columns involving other colours. The previous and new depth-n targets
have exact preimages in their assigned colour. -/
theorem star_write
    (p : Basis (Blocks J d m l) ℂ (X ⊕ Slots J m l → ℂ))
    (hold : ∀ a i, p (.inl (a,i)) = includeOld X _ (b (a,i)))
    (hnew : ∀ a r i, p (.inr ((a,r),i)) = star b len q s t η a r i)
    (c : Basis (J × Fin (d+m*l)) ℂ (X ⊕ Slots J m l → ℂ))
    (same : ∀ a j, tail c a j = tail (flatBasis p) a j)
    {C : Op (X ⊕ Slots J m l)} (hc : Extends c C) (n : ℕ) (hn : n ≤ d) (a : J) :
    (∀ v ∈ tail c a 0, F (crop X _ ((C^k) v)) = 0) ∧
    (∀ y : X → ℂ, (∃ u ∈ tail b a 0, (A^n) u = y) →
      ∃ v ∈ tail c a 0, (C^n) v = includeOld X _ y) ∧
    (∀ r i, ∃ v ∈ tail c a 0, (C^n) v = star b len q s t η a r i) := by
  have kill (j : Fin m) (i : Fin l) :
      (F.comp (crop X _)) (p (.inr ((a,j),i))) = 0 := by
    rw [hnew]
    exact star_unread b len q s t η ha F k hk prev a j i
  obtain ⟨zero,old,fresh⟩ := preserve_write p b (includeOld X _) hold c same
    (F.comp (crop X _)) a k n hn ha hc (prev a) kill
  refine ⟨zero,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact old u hu
  intro r i
  rw [← hnew]
  exact fresh r i

#print axioms star_unread
#print axioms star_write
end OrbitRows.Splice.Geo
