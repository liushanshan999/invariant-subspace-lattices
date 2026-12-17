import OrbitSeqDiagLink
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Schedule
open OrbitRows

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

abbrev Segment (X : Type) [Fintype X] := X ≃ Fin (Fintype.card X)

def index (s : Segment X) : X ↪ ℕ where
  toFun x := (s x).val
  inj' := fun _ _ h => s.injective (Fin.ext h)

theorem initial_segment (s : Segment X) (n : ℕ) :
    n ∈ Set.range (index s) ↔ n < Fintype.card X := by
  constructor
  · rintro ⟨x,rfl⟩
    exact (s x).isLt
  intro h
  obtain ⟨x,hx⟩ := s.surjective ⟨n,h⟩
  exact ⟨x,congrArg Fin.val hx⟩

def append (s : Segment X) (Z : Type) [Fintype Z] : Segment (X ⊕ Z) :=
  ((Equiv.sumCongr s (Fintype.equivFin Z)).trans finSumFinEquiv).trans
    (finCongr Fintype.card_sum.symm)

theorem append_old (s : Segment X) (x : X) : index (append s Z) (.inl x) = index s x := rfl

theorem append_new (s : Segment X) (z : Z) :
    index (append s Z) (.inr z) = Fintype.card X + ((Fintype.equivFin Z) z).val := rfl

def extend (s : Segment X) (e : (X ⊕ X) ⊕ Z ≃ Y) : Segment Y :=
  (e.symm.trans (append (append s X) Z)).trans (finCongr (Fintype.card_congr e))

def split (s : Segment X) (e : (X ⊕ X) ⊕ Z ≃ Y) :
    Split (index s) (index (extend s e)) Z where
  e := e
  old x := by
    change (append (append s X) Z (e.symm (e (.inl (.inl x))))).val = _
    rw [e.symm_apply_apply]
    rfl

theorem link_apply (s : Segment X) (e : (X ⊕ X) ⊕ Z ≃ Y)
    (v : X → ℂ) (t : (X ⊕ X) ⊕ Z) :
    link (index s) (index (extend s e)) v (e t) =
      Sum.elim (Sum.elim v (fun _ => 0)) (fun _ => 0) t := by
  rcases t with (x|x)|z
  · exact (split s e).on_link v x
  · exact (split s e).off_link v _ (by intro y; simp)
  exact (split s e).off_link v _ (by intro y; simp)

theorem larger [Nonempty X] (e : (X ⊕ X) ⊕ Z ≃ Y) :
    Fintype.card X < Fintype.card Y := by
  rw [← Fintype.card_congr e,Fintype.card_sum,Fintype.card_sum]
  have := Fintype.card_pos (α := X)
  omega

#print axioms initial_segment
#print axioms append_old
#print axioms append_new
#print axioms link_apply
#print axioms larger
end OrbitSeq.Schedule
