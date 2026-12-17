import OrbitGrowthCarry

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Growth
open Module Build OrbitInsert Submodule
variable {J K X Y Z : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z]
  {d l m e : ℕ} (b : Basis (J × Fin d) ℂ (X → ℂ))
  (P : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (R : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ))
  (G : Op X) (q : Fin m → Rule (J ⊕ K))
  (w : Basis ((J ⊕ K) × Fin e) ℂ (Deck J K Y l m ⊕ Z → ℂ))

def Returns (β ε : ℝ) : Prop :=
  let U := Deck J K Y l m
  let put := (includeOld U Z).comp (push J K l m P)
  (∀ a, (tail b a 0).map put ≤ tail w (.inl a) 0) ∧
  (∀ a : J, ∀ S : Finset (J ⊕ K), (∃ i, (q i).src = Sum.inl a ∧ team (q i) = S) →
    ∃ E : (X → ℂ) →ₗ[ℂ] (U ⊕ Z → ℂ), Bound (fun x => E (unitCol x)) ε ∧
      (∀ x, crop _ _ (crop U Z (E x)) = 0) ∧
      ∀ x ∈ tail b a 0, put x + E x ∈ colours w S 0) ∧
  ∃ p : Basis ((J ⊕ K) × Fin l) ℂ (Y ⊕ K × Fin l → ℂ),
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
    SmallRead p (zero_add l) q t (fun k => outgoing K l (R k)) G s β ∧
    let back := fun I k => (pull p q s t I (R k)).comp (crop U Z)
    (∀ I k x, back I k (put x) = x) ∧
    ∀ (I : Finset (J ⊕ K)) (A : Finset J), (∀ a, Sum.inl a ∈ I ↔ a ∈ A) → Respects q I →
      (colours b A 0).map put ≤ colours w I 0 ∧
      ∀ k, (colours w I 0).map (back I k) = colours b A 0

theorem returns_of_relations {β ε : ℝ} (he : 0 ≤ ε)
    {v : Basis ((J ⊕ K) × Fin (l+m*l)) ℂ (Deck J K Y l m → ℂ)}
    (h : Relations b P R G q v β ε)
    (inc : ∀ a, (tail v a 0).map (includeOld _ Z) ≤ tail w a 0)
    (ret : ∀ I, (colours w I 0).map (crop _ Z) = colours v I 0) :
    Returns b P R G q w β ε := by
  obtain ⟨hp,join,p,s,t,hs,ht,small,inv,ideal⟩ := h
  refine ⟨?_,?_,p,s,t,hs,ht,small,inv,?_⟩
  · rintro a _ ⟨x,hx,rfl⟩
    exact inc _ ⟨_,hp a ⟨x,hx,rfl⟩,rfl⟩
  · intro a S rule
    obtain ⟨E,err,zero,hit⟩ := join a S rule
    refine ⟨(includeOld _ Z).comp E,lift_rows err he,zero,?_⟩
    intro x hx
    simp only [LinearMap.comp_apply,← map_add]
    exact pass_colours v w _ inc S ⟨_,hit x hx,rfl⟩
  intro I A matchI ok
  obtain ⟨old,back⟩ := ideal I A matchI ok
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact pass_colours v w _ inc I ⟨_,old ⟨x,hx,rfl⟩,rfl⟩
  intro k
  simp only [Submodule.map_comp,ret,back]

#print axioms returns_of_relations
end OrbitRows.Splice.Geo.Growth
