import OrbitGaugePair
import OrbitSeqDiagLink

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Repair
open OrbitSeq OrbitInsert Carry
variable {X Y Z : Type} {i : X ↪ ℕ} {j : Y ↪ ℕ} (r : Split i j Z)

def second : X ↪ ℕ where
  toFun x := j (r.e (.inl (.inr x)))
  inj' := fun _ _ h => Sum.inr.inj (Sum.inl.inj (r.e.injective (j.injective h)))

theorem second_inside : Set.range (second r) ⊆ Set.range j := by
  rintro _ ⟨x,rfl⟩
  exact ⟨r.e (.inl (.inr x)),rfl⟩

theorem second_fresh (x : X) : second r x ∉ Set.range i := by
  rintro ⟨y,h⟩
  exact Sum.inl_ne_inr (Sum.inl.inj (r.e.injective (j.injective ((r.old y).trans h))))

variable [Fintype X]

theorem second_off (u : X → ℂ) (k : (X ⊕ X) ⊕ Z) (h : ∀ x, .inl (.inr x) ≠ k) :
    link (second r) j u (r.e k) = 0 := by
  apply coord_put_off supScale (second r) u (n := j (r.e k))
  rintro ⟨x,hx⟩
  exact h x (r.e.injective (j.injective hx))

theorem embed_pair (v u : X → ℂ) :
    embed r.e (Sum.elim v u) = link i j v + link (second r) j u := by
  funext y
  obtain ⟨k,rfl⟩ := r.e.surjective y
  change Sum.elim (Sum.elim v u) (0 : Z → ℂ) (r.e.symm (r.e k)) =
    link i j v (r.e k) + link (second r) j u (r.e k)
  rw [Equiv.symm_apply_apply]
  rcases k with (x|x)|z
  · rw [r.on_link,second_off _ _ _ (by intro y; simp),add_zero]
    rfl
  · rw [r.off_link _ _ (by intro y; simp),zero_add]
    exact (coord_put_on supScale (second r) u x).symm
  rw [r.off_link _ _ (by intro y; simp),second_off _ _ _ (by intro y; simp),add_zero]
  rfl

theorem old_link : oldAt r.e = link i j := by
  apply LinearMap.ext
  intro x
  change embed r.e (Sum.elim x (0 : X → ℂ)) = _
  rw [embed_pair,map_zero,add_zero]

variable [Fintype Y]

omit [Fintype X] in
theorem read_old (v : Y → ℂ) (x : X) :
    link j i v x = extract r.e v (.inl x) := by
  change coord supScale (i x) (put supScale j v) = v (r.e (.inl (.inl x)))
  rw [← r.old,coord_put_on]

omit [Fintype X] in
theorem read_second (v : Y → ℂ) (x : X) :
    link j (second r) v x = extract r.e v (.inr x) :=
  coord_put_on supScale j v (r.e (.inl (.inr x)))

#print axioms second_inside
#print axioms second_fresh
#print axioms second_off
#print axioms embed_pair
#print axioms old_link
#print axioms read_old
#print axioms read_second
end OrbitRows.Splice.Geo.Repair
