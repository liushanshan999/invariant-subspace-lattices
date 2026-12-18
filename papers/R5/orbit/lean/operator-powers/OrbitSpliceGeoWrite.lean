import OrbitSpliceGeo

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build Submodule
variable {J X Y : Type} {d m l : ℕ}
    (p : Basis (Blocks J d m l) ℂ (X → ℂ))
    (b : Basis (J × Fin d) ℂ (Y → ℂ)) (U : (Y → ℂ) →ₗ[ℂ] (X → ℂ))
    (hold : ∀ a i, p (.inl (a,i)) = U (b (a,i)))
    (c : Basis (J × Fin (d+m*l)) ℂ (X → ℂ))
    (same : ∀ a k, tail c a k = tail (flatBasis p) a k)

include same in
theorem copy_mem (a : J) (j : Fin m) (i : Fin l) {k : ℕ} (hk : k ≤ d) :
    p (.inr ((a,j),i)) ∈ tail c a k := by
  rw [same,← flat_aux]
  exact mem_tail _ _ _ (hk.trans (Nat.le_add_right _ _))

include hold same in
theorem keep_tail (a : J) (k : ℕ) {v : Y → ℂ} (hv : v ∈ tail b a k) :
    U v ∈ tail c a k := by
  have sub : tail b a k ≤ (tail c a k).comap U := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change U (b (a,i)) ∈ tail c a k
    rw [same,← hold,← flat_main]
    exact mem_tail _ _ _ hi
  exact sub hv

include hold same in
theorem kill_tail {E : Type} [AddCommGroup E] [Module ℂ E]
    (F : (X → ℂ) →ₗ[ℂ] E) (a : J) (k : ℕ)
    (prev : ∀ v ∈ tail b a k, F (U v) = 0)
    (kill : ∀ j i, F (p (.inr ((a,j),i))) = 0) :
    tail c a k ≤ LinearMap.ker F := by
  rw [same]
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  change F (flatBasis p (a,i)) = 0
  obtain ⟨u,hu⟩ := (flatten J d m l).surjective (a,i)
  rcases u with ⟨x,z⟩ | ⟨⟨x,j⟩,z⟩
  · change (x,mainPos m l z) = (a,i) at hu
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hu
    rw [flat_main,hold]
    exact prev _ (mem_tail b x z hi)
  change (x,auxPos d j z) = (a,i) at hu
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hu
  rw [flat_aux]
  exact kill _ _

include hold same in
/-- The links may change the preimages, but preserve the exact depth of
every old vector and put the entire family of additional columns behind it. -/
theorem preserve_write {E : Type} [AddCommGroup E] [Module ℂ E]
    (F : (X → ℂ) →ₗ[ℂ] E) (a : J) (k n : ℕ) (hn : n ≤ d)
    {A : Op Y} {C : Op X} (ha : Extends b A) (hc : Extends c C)
    (prev : ∀ v ∈ tail b a 0, F (U ((A^k) v)) = 0)
    (kill : ∀ j i, F (p (.inr ((a,j),i))) = 0) :
    (∀ v ∈ tail c a 0, F ((C^k) v) = 0) ∧
    (∀ v ∈ tail b a 0, ∃ w ∈ tail c a 0, (C^n) w = U ((A^n) v)) ∧
    (∀ j i, ∃ w ∈ tail c a 0, (C^n) w = p (.inr ((a,j),i))) := by
  have old (v : Y → ℂ) (hv : v ∈ tail b a k) : F (U v) = 0 := by
    rw [← zero_add k,← tail_map b A ha] at hv
    obtain ⟨u,hu,rfl⟩ := hv
    exact prev u hu
  have done := kill_tail p b U hold c same F a k old kill
  rw [← zero_add k,← tail_map c C hc] at done
  have back (v : X → ℂ) (hv : v ∈ tail c a n) :
      ∃ w ∈ tail c a 0, (C^n) w = v := by
    rw [← zero_add n,← tail_map c C hc] at hv
    exact hv
  refine ⟨fun v hv => done ⟨v,hv,rfl⟩,?_,fun j i => back _ (copy_mem p c same a j i hn)⟩
  intro v hv
  apply back
  apply keep_tail p b U hold c same
  rw [← show (tail b a 0).map (A^n) = tail b a n by rw [tail_map b A ha,zero_add]]
  exact ⟨v,hv,rfl⟩

#print axioms copy_mem
#print axioms keep_tail
#print axioms kill_tail
#print axioms preserve_write
end OrbitRows.Splice.Geo
