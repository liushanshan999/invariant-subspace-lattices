import OrbitSeqDiag
import OrbitSeqLink

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open OrbitRows
variable {X Y Z : Type} {i : X ↪ ℕ} {j : Y ↪ ℕ}

/-- Only the first copy retains its physical coordinates. -/
structure Split (i : X ↪ ℕ) (j : Y ↪ ℕ) (Z : Type) where
  e : ((X ⊕ X) ⊕ Z) ≃ Y
  old : ∀ x, j (e (.inl (.inl x))) = i x

namespace Split
variable (r : Split i j Z) (p : Scale)

include r in
theorem subset : Set.range i ⊆ Set.range j := by
  rintro _ ⟨x,rfl⟩
  exact ⟨r.e (.inl (.inl x)),r.old x⟩

variable [Fintype X]
theorem on_link (v : X → ℂ) (x : X) :
    link i j v (r.e (.inl (.inl x))) = v x := by
  change coord supScale (j (r.e (.inl (.inl x)))) (put supScale i v) = _
  rw [r.old,coord_put_on]

theorem off_link (v : X → ℂ) (t : (X ⊕ X) ⊕ Z) (h : ∀ x, .inl (.inl x) ≠ t) :
    link i j v (r.e t) = 0 := by
  apply coord_put_off supScale i v (n := j (r.e t))
  rintro ⟨x,hx⟩
  exact h x (r.e.injective (j.injective ((r.old x).trans hx)))

theorem diag_link (U V : Op X) (L : Op Z) (v : X → ℂ) :
    diag r.e U V L (link i j v) = link i j (U v) := by
  have h₁ : (fun x => link i j v (r.e (.inl (.inl x)))) = v := funext (r.on_link v)
  have h₂ : (fun x => link i j v (r.e (.inl (.inr x)))) = 0 := by
    funext x
    exact r.off_link v _ (by intro y; simp)
  have h₃ : (fun z => link i j v (r.e (.inr z))) = 0 := by
    funext z
    exact r.off_link v _ (by intro y; simp)
  funext y
  obtain ⟨t,rfl⟩ := r.e.surjective y
  change Sum.elim (Sum.elim (U (fun x => link i j v (r.e (.inl (.inl x)))))
    (V (fun x => link i j v (r.e (.inl (.inr x))))))
    (L (fun z => link i j v (r.e (.inr z)))) (r.e.symm (r.e t)) = _
  rw [h₁,h₂,h₃,map_zero,map_zero,Equiv.symm_apply_apply]
  rcases t with (x|x)|z
  · exact (r.on_link _ x).symm
  · exact (r.off_link _ _ (by intro y; simp)).symm
  · exact (r.off_link _ _ (by intro y; simp)).symm

variable [Fintype Y]
theorem lift_old (U V : Op X) (L : Op Z) (x : Space p) :
    lift p j (diag r.e U V L) (cut p i x) = lift p i U x := by
  change put p j (diag r.e U V L (read p j (put p i (read p i x)))) = _
  rw [read_link,r.diag_link,put_link _ _ _ r.subset]
  rfl

theorem lift_head (U W V : Op X) (L : Op Z) (x : Space p)
    (h : lift p i U x = lift p i W x) :
    lift p j (diag r.e U V L) x = lift p j (diag r.e W V L) x := by
  have hh := congrArg (read p i) h
  change read p i (put p i (U (read p i x))) = read p i (put p i (W (read p i x))) at hh
  rw [read_put,read_put] at hh
  have hv : (fun a => read p j x (r.e (.inl (.inl a)))) = read p i x := by
    funext a
    change coord p (j (r.e (.inl (.inl a)))) x = _
    rw [r.old]
    rfl
  apply congrArg (put p j)
  apply congrArg (perm r.e)
  change Sum.elim (Sum.elim (U (fun a => read p j x (r.e (.inl (.inl a))))) _) _ =
    Sum.elim (Sum.elim (W (fun a => read p j x (r.e (.inl (.inl a))))) _) _
  rw [hv,hh]

#print axioms subset
#print axioms on_link
#print axioms off_link
#print axioms diag_link
#print axioms lift_old
#print axioms lift_head
end Split
end OrbitSeq
