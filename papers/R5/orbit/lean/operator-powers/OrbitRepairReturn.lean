import OrbitRepairWriter
import OrbitRepairPad
import OrbitGrowthReturn

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Repair
open OrbitSeq OrbitInsert Build Carry Module Growth
variable {J K X Y Z : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {d l m e : ℕ} {b : Basis (J × Fin d) ℂ (X → ℂ)}
    {P : (X → ℂ) →ₗ[ℂ] (Y → ℂ)} {R : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ)}
    {G : Op X} {q : Fin m → Rule (J ⊕ K)}
    {w : Basis ((J ⊕ K) × Fin e) ℂ (Deck J K Y l m ⊕ Z → ℂ)}
    {β ε : ℝ}

local instance deckEq (l m : ℕ) : DecidableEq (Deck J K Y l m) :=
  letI : DecidableEq (Y ⊕ K × Fin l) := inferInstance
  letI : DecidableEq (Slots (J ⊕ K) m l) := inferInstance
  inferInstance

/-- Growth, repair and final padding use the same two ordinary readings.
The same corrected maps work simultaneously for every respected trace. -/
theorem ordinary (r : Returns b P R G q w β ε) (hb : 0 ≤ β)
    (H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)) :
    let U := Deck J K Y l m
    let D := extendChart (extendChart (extendChart H (K × Fin l)) (Slots (J ⊕ K) m l)) Z
    let put := (includeOld U Z).comp (push J K l m P)
    let F := fun k => ((outgoing K l (R k)).comp (crop _ (Slots (J ⊕ K) m l))).comp (crop U Z)
    ∃ B : Finset (J ⊕ K) → Bool → (U ⊕ Z → ℂ) →ₗ[ℂ] (X → ℂ),
      Ports G D β put F B ∧ (∀ I k x, B I k (put x) = x) ∧
      ∀ (I : Finset (J ⊕ K)) (A : Finset J), (∀ a, Sum.inl a ∈ I ↔ a ∈ A) →
        Respects q I → ∀ k, (colours w I 0).map (B I k) = colours b A 0 := by
  intro U D put F
  obtain ⟨_,_,p,s,t,_,_,small,inv,ideal⟩ := r
  refine ⟨fun I k => (pull p q s t I (R k)).comp (crop U Z),⟨?_,?_⟩,inv,?_⟩
  · intro I k x
    exact delta_pad_old p (zero_add l) q s t (fun k => outgoing K l (R k)) I k Z
      (incoming K l P x)
  · exact fun I k => control_pad small hb (extendChart H (K × Fin l)) I k Z
  exact fun I A matchI ok => (ideal I A matchI ok).2

#print axioms ordinary
end OrbitRows.Splice.Geo.Repair
