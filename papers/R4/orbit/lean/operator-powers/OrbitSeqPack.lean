import OrbitSeqDiagLink

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open OrbitRows
variable {X Y Z W : Type}

/-- Add a fresh summand after the shift without changing the first
coordinate. Iteration handles banks, new colours, slots and extra gaps. -/
def appendBlock (e : ((X ⊕ X) ⊕ Z) ≃ Y) (W : Type) :
    ((X ⊕ X) ⊕ (Z ⊕ W)) ≃ (Y ⊕ W) :=
  (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr e (Equiv.refl W))

theorem append_old (e : ((X ⊕ X) ⊕ Z) ≃ Y) (x : X) :
    appendBlock e W (.inl (.inl x)) = .inl (e (.inl (.inl x))) := rfl

theorem diag_first (U V : Op X) (L : Op Z) :
    diag (Equiv.refl _) U V L = paired (paired U V) L := rfl

theorem diag_append (e : ((X ⊕ X) ⊕ Z) ≃ Y) (U V : Op X) (L : Op Z) (M : Op W) :
    diag (appendBlock e W) U V (paired L M) = paired (diag e U V L) M := by
  apply LinearMap.ext
  intro v
  funext y
  cases y with
  | inl y =>
    change Sum.elim _ _ ((Equiv.sumAssoc (X ⊕ X) Z W) (.inl (e.symm y))) =
      Sum.elim _ _ (e.symm y)
    cases e.symm y <;> rfl
  | inr w => rfl

theorem diag_pad (e : ((X ⊕ X) ⊕ Z) ≃ Y) (U V : Op X) :
    diag (appendBlock e W) U V 0 = paired (diag e U V 0) 0 := by
  have eq : paired (0 : Op Z) (0 : Op W) = 0 := by
    apply LinearMap.ext
    intro v
    funext i
    cases i <;> rfl
  rw [← eq,diag_append]

theorem pad_power [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
    {L : Op Z} {k : ℕ} {r : ℝ} (hk : 0 < k) (hr : 0 ≤ r) (hl : Good (L^k) r) :
    Good ((paired L (0 : Op W))^k) r := by
  rw [paired_power,zero_pow hk.ne']
  simpa only [max_self] using paired_good hl (zero_good (X := W) hr)

#print axioms append_old
#print axioms diag_first
#print axioms diag_append
#print axioms diag_pad
#print axioms pad_power
end OrbitSeq
