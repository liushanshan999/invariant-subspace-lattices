import OrbitWindowsPower

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Stages
open OrbitRows OrbitRows.Splice
variable {X Y Z : Type} {i : X ↪ ℕ} {j : Y ↪ ℕ} (r : Split i j Z)

def old : X ↪ Y where
  toFun x := r.e (.inl (.inl x))
  inj' := fun _ _ h => Sum.inl.inj (Sum.inl.inj (r.e.injective h))

variable [Fintype X] [DecidableEq X] [DecidableEq Y]

theorem old_unit (x : X) : link i j (unitCol x) = unitCol (old r x) := by
  funext y
  obtain ⟨t,rfl⟩ := r.e.surjective y
  change _ = unitCol (r.e (.inl (.inl x))) (r.e t)
  rcases t with (z|z)|z
  · rw [r.on_link]
    simp [unitCol]
  · rw [r.off_link _ _ (by intro a; simp)]
    simp [unitCol]
  rw [r.off_link _ _ (by intro a; simp)]
  simp [unitCol]

variable [Fintype Y] {T A : Op X} {L : Op Z} {U : Op Y} {d k : ℕ} {δ : ℝ}

theorem move (low : Stable U (diag r.e T A L) d δ) (hd : k < d) :
    Bound (coeff ((U^k).comp (link i j) - (link i j).comp (T^k))) δ := by
  have h := low.1 k hd
  rw [diagonal] at h
  have eq : coeff ((U^k).comp (link i j) - (link i j).comp (T^k)) =
      columns (U^k - diag r.e (T^k) (A^k) (L^k)) ∘ old r := by
    funext x
    change (U^k) (link i j (unitCol x)) - link i j ((T^k) (unitCol x)) =
      (U^k) (unitCol (old r x)) - diag r.e (T^k) (A^k) (L^k) (unitCol (old r x))
    rw [← old_unit, r.diag_link]
  rw [eq]
  exact Bound.restrict h (old r)

#print axioms old_unit
#print axioms move
end OrbitSeq.Stages
