import OrbitWindows

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Stages
open OrbitRows OrbitRows.Splice Finset
variable {X Y Z : Type}

theorem diagonal (e : ((X ⊕ X) ⊕ Z) ≃ Y) (T A : Op X) (L : Op Z) (k : ℕ) :
    (diag e T A L)^k = diag e (T^k) (A^k) (L^k) := by
  simpa [poly] using diag_poly e T A L {k} (fun _ => 1)

variable [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {e : ((X ⊕ X) ⊕ Z) ≃ Y} {T A : Op X} {L : Op Z} {U V : Op Y}
    {d k : ℕ} {δ b : ℝ}

theorem power_step (low : Stable U (diag e T A L) d δ) (hd : k < d)
    (ht : Good (T^k) b) (ha : Good (A^k) b) (hl : Good (L^k) b) : Good (U^k) (b+δ) := by
  have err := low.1 k hd
  rw [diagonal] at err
  have h := err.plus (diag_good e ht ha hl)
  rw [sub_add_cancel,add_comm] at h
  exact h

/-- A single perturbation is charged per step, since on the old blocks
the two norms are combined by maximum, not addition. -/
theorem power_pair (low : Stable U (diag e T A L) d δ) (aux : Stable V (diag e A A L) d δ)
    (hk : 0 < k) (hd : k < d) (hl : Good (L^k) 2) (hδ : 0 ≤ δ) :
    envelope U V k ≤ max (envelope T A k) 2 + δ := by
  have h := controls T A hk
  have ht := Bound.mono h.1 (le_max_left _ 2)
  have ha := Bound.mono h.2 (le_max_left _ 2)
  have hz := Bound.mono hl (le_max_right (envelope T A k) _)
  have hb : 0 ≤ max (envelope T A k) 2 := le_max_of_le_left (nonneg T A k)
  exact (least U V hk (add_nonneg hb hδ)).mpr
    ⟨power_step low hd ht ha hz,power_step aux hd ha ha hz⟩

#print axioms diagonal
#print axioms power_step
#print axioms power_pair
end OrbitSeq.Stages
