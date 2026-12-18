import OrbitRepair
import OrbitHeadCuts

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Repair
open OrbitSeq OrbitClosed
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} (f : a.Palette J P)

theorem part_eq {n : ℕ} {I K : Idl P} (h : ∀ i ∈ f.traces n, I.val i = K.val i) :
    f.part n I = f.part n K := by
  unfold Windows.Palette.part sectionOf
  rw [marks_eq _ _ _ h]

/-- Select by the pair of finite subspaces, not by the entire ideal.
The next trace determines both entries of the pair. -/
theorem uniform (n : ℕ) (G : Op (X n)) (H : (X (n+1) → ℂ) ≃ₗ[ℂ] (X (n+1) → ℂ))
    (b : ℝ) (F : Bool → (X (n+1) → ℂ) →ₗ[ℂ] (X n → ℂ))
    (fix : ∀ (I : Idl P) k, ∃ D, Control G H D b ∧
      (∀ x, D (link (a.i n) (a.i (n+1)) x) = 0) ∧
      (f.part (n+1) I).map (F k + D) ≤ f.part n I) :
    ∃ D : Idl P → Bool → (X (n+1) → ℂ) →ₗ[ℂ] (X n → ℂ),
      (∀ I K : Idl P, (∀ i ∈ f.traces (n+1), I.val i = K.val i) → D I = D K) ∧
      ∀ I k, Control G H (D I k) b ∧
        (∀ x, D I k (link (a.i n) (a.i (n+1)) x) = 0) ∧
        (f.part (n+1) I).map (F k + D I k) ≤ f.part n I := by
  let pair := fun I : Idl P => (f.part (n+1) I,f.part n I)
  let repr := fun s : Set.range pair => Classical.choose s.property
  choose E hE using fix
  refine ⟨fun I => E (repr ⟨pair I,I,rfl⟩),?_,?_⟩
  · intro I K eq
    have e : pair I = pair K := Prod.ext (part_eq f eq)
      (part_eq f (fun i hi => eq i (f.grow (Nat.le_succ n) hi)))
    exact congrArg (fun s => E (repr s)) (Subtype.ext e)
  intro I k
  let s : Set.range pair := ⟨pair I,I,rfl⟩
  have e : pair (repr s) = pair I := Classical.choose_spec s.property
  obtain ⟨c,z,h⟩ := hE (repr s) k
  refine ⟨c,z,?_⟩
  have e₁ : f.part (n+1) (repr s) = f.part (n+1) I := congrArg Prod.fst e
  have e₂ : f.part n (repr s) = f.part n I := congrArg Prod.snd e
  rw [e₁,e₂] at h
  exact h

#print axioms part_eq
#print axioms uniform
end OrbitRows.Splice.Geo.Repair
