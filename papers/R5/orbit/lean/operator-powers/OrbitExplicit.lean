import OrbitBatchFinalResult

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open OrbitClosed Set Polynomial

variable {P : Type} [SemilatticeSup P] [OrderBot P]
    {p : Scale} {T : ∀ r, Space r →L[ℂ] Space r}

/-- The ideal is unique even when the vector is zero. It is independent of
both the power and the initial segment removed from the orbit. -/
theorem unique_ideal [Countable P] (h : Heads P (Space p)) (result : h.Result (T p))
    (powers : ∀ q : ℕ, 0 < q → ∀ f, OrbitPower.Approx T q f) (x : Space p) :
    ∃! I, closure (range fun f : ℂ[X] => aeval (T p) f x) = (h.M I : Set (Space p)) ∧
      ∀ q : ℕ, 0 < q → ∀ N : ℕ,
        closure {y | ∃ n : ℕ, N ≤ n ∧ ((T p ^ q) ^ n) x = y} = (h.M I : Set (Space p)) := by
  obtain ⟨I,hi⟩ := result.1 x
  have he := (OrbitPower.tail_closure T 1 (powers 1 Nat.zero_lt_one) p x 0).symm.trans
    (hi 1 Nat.zero_lt_one 0)
  refine ⟨I,⟨he,hi⟩,?_⟩
  intro J hj
  have eq : h.M J = h.M I := SetLike.coe_injective (hj.1.symm.trans he)
  have ji := (h.reflects J I).mp eq.le
  have ij := (h.reflects I J).mp eq.ge
  apply Subtype.ext
  funext i
  exact Bool.eq_iff_iff.mpr ⟨ji i, ij i⟩

/-- A single dense Gδ of generators works for all positive powers. -/
theorem joint_generators (h : Heads P (Space p)) (t : Space p →L[ℂ] Space p)
    (result : h.Result t) (I : Idl P) :
    ∃ G : Set (h.M I), Dense G ∧ IsGδ G ∧ ∀ q : ℕ, 0 < q →
      G = {x : h.M I | closure (range fun n : ℕ => ((t ^ q) ^ n) x.val) =
        (h.M I : Set (Space p))} := by
  refine ⟨h.generators I,(result.2.1 I).1,(result.2.1 I).2,?_⟩
  intro q hq
  rw [← (result.2.2 q hq).2.1 I]
  ext x
  simp only [mem_setOf_eq, Heads.orbit, Nat.zero_le, true_and, Set.range]

#print axioms unique_ideal
#print axioms joint_generators
end OrbitSeq
