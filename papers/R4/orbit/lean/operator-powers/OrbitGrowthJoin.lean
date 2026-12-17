import OrbitGrowthRelations
import OrbitLaneRules

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Growth
open Module Build OrbitInsert Submodule
variable {J K X Y : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype X] [DecidableEq X] [Fintype Y]
  {d l m : ℕ} (b : Basis (J × Fin d) ℂ (X → ℂ))
  (P : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (q : Fin m → Rule (J ⊕ K))
  (w : Basis ((J ⊕ K) × Fin (l+m*l)) ℂ (Deck J K Y l m → ℂ))

def Joins (ε : ℝ) : Prop :=
  ∀ a : J, ∀ S : Finset (J ⊕ K), (∃ r, (q r).src = Sum.inl a ∧ team (q r) = S) →
    ∃ E : (X → ℂ) →ₗ[ℂ] (Deck J K Y l m → ℂ),
      Bound (fun x => E (unitCol x)) ε ∧ (∀ x, crop _ _ (E x) = 0) ∧
      ∀ x ∈ tail b a 0, push J K l m P x + E x ∈ colours w S 0

theorem joins_of_write (u : Basis (J × Fin l) ℂ (Y → ℂ))
    (hp : ∀ a, (tail b a 0).map P ≤ tail u a 0)
    (p : Basis ((J ⊕ K) × Fin l) ℂ (Y ⊕ K × Fin l → ℂ))
    (same : ∀ a k, tail p a k = tail (lifted K u) a k)
    {T : Op (Deck J K Y l m)} {ε : ℝ}
    (h : Writes (H := 0) p q (incoming K l P) ε T w) : Joins b P q w ε := by
  obtain ⟨E,bound,zero,D,range,hit⟩ := h
  rintro a S ⟨r,src,rfl⟩
  refine ⟨E r,bound r,zero r,?_⟩
  intro x hx
  have mem : incoming K l P x ∈ tail p (q r).src 0 := by
    rw [src]
    exact enter b u p same P hp a ⟨x,hx,rfl⟩
  have eq := hit r x mem
  rw [pow_zero,Module.End.one_apply] at eq
  unfold push
  rw [LinearMap.comp_apply,← eq]
  apply sum_mem
  intro j hj
  exact colour_le w hj 0 (range j r ⟨x,rfl⟩)

theorem joins_all {ε : ℝ} (h : Joins b P q w ε)
    {A : Finset (J ⊕ K) → Prop} (ha : CompleteRules A q)
    (a : J) (S : Finset (J ⊕ K)) (hs : S.Nonempty)
    (force : ∀ I, A I → S ⊆ I → Sum.inl a ∈ I) :
    ∃ E : (X → ℂ) →ₗ[ℂ] (Deck J K Y l m → ℂ),
      Bound (fun x => E (unitCol x)) ε ∧ (∀ x, crop _ _ (E x) = 0) ∧
      ∀ x ∈ tail b a 0, push J K l m P x + E x ∈ colours w S 0 :=
  h a S (ha.2 _ _ hs force)

#print axioms joins_of_write
#print axioms joins_all
end OrbitRows.Splice.Geo.Growth
