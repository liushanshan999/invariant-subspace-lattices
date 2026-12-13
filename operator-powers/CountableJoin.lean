import Std

/- Discrete lemmas for the ideal lattice construction. No analytic structure
   is imposed on X. The vector identities expose their algebraic hypotheses. -/
namespace CountableJoin

variable {X P : Type}

-- With zero-based columns, s = r records that no column is missing.
theorem first_missing (keep : Nat → Prop) (r : Nat) :
    ∃ s, s ≤ r ∧ (∀ j, j < s → keep j) ∧ (s < r → ¬ keep s) := by
  induction r with
  | zero => exact ⟨0, Nat.le_refl _, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨s, le, before, out⟩ := ih
    by_cases h : s < r
    · exact ⟨s, by omega, before, fun _ => out h⟩
    have eq : s = r := by omega
    subst s
    by_cases last : keep r
    · refine ⟨r+1, Nat.le_refl _, ?_, by simp⟩
      intro j hj
      by_cases a : j = r
      · exact a.symm ▸ last
      · exact before j (by omega)
    · exact ⟨r, by omega, before, fun _ => last⟩

-- Potential at vertex 0 is t. On the internal coordinates we extend
-- the functional by its negative, and the last coordinate is zero.
def cut (zero t : X) (s j : Nat) := if j ≤ s then t else zero

theorem corrected_path (sub : X → X → X) (zero t : X)
    (self : ∀ a, sub a a = zero) (right : ∀ a, sub a zero = a)
    (keep : Nat → Prop) (r : Nat)
    (full : (∀ j, j < r → keep j) → t = zero) :
    ∃ s, s ≤ r ∧ cut zero t s 0 = t ∧ cut zero t s r = zero ∧
      (∀ j, j < r → keep j → sub (cut zero t s j) (cut zero t s (j+1)) = zero) ∧
      (∀ j, j < r → sub (cut zero t s j) (cut zero t s (j+1)) =
        if j = s then t else zero) := by
  obtain ⟨s, le, before, out⟩ := first_missing keep r
  have edge : ∀ j, j < r → sub (cut zero t s j) (cut zero t s (j+1)) =
        if j = s then t else zero := by
    intro j _
    by_cases eq : j = s
    · subst j
      have h : ¬ s+1 ≤ s := by omega
      simp [cut, h, right]
    by_cases b : j < s
    · simp [cut, eq, Nat.le_of_lt b, show j + 1 ≤ s by omega, self]
    · simp [cut, eq, show ¬j ≤ s by omega, show ¬j+1 ≤ s by omega, self]
  refine ⟨s, le, by simp [cut], ?_, ?_, edge⟩
  · by_cases b : r ≤ s
    · have ht := full (fun j hj => before j (by omega))
      simp [cut, ht]
    · simp [cut, b]
  · intro j hj keepj
    have ne : j ≠ s := by
      intro eq
      subst j
      exact out hj keepj
    rw [edge j hj, if_neg ne]

-- Decode the last coordinate using injectivity, then every earlier column.
theorem recover_unique (sub : X → X → X) (scale : X → X)
    (cancel : ∀ a b c, sub a c = sub b c → a = b)
    (inj : ∀ a b, scale a = scale b → a = b)
    (x y : Nat → X) (r : Nat) (last : scale (x r) = scale (y r))
    (rows : ∀ j, j < r → sub (x j) (x (j+1)) = sub (y j) (y (j+1))) :
    ∀ j, j ≤ r → x j = y j := by
  induction r with
  | zero =>
    intro j le
    have eq : j = 0 := by omega
    subst j
    exact inj _ _ last
  | succ r ih =>
    have endEq := inj _ _ last
    have row := rows r (Nat.lt_succ_self r)
    rw [endEq] at row
    have prev := cancel _ _ _ row
    intro j hj
    by_cases eq : j = r+1
    · subst j
      exact endEq
    · exact ih (congrArg scale prev) (fun i hi => rows i (by omega)) j (by omega)

def walk (add sub : X → X → X) (zero : X) (x : Nat → X) : Nat → X
  | 0 => zero
  | k+1 => add (walk add sub zero x k) (sub (x k) (x (k+1)))

theorem telescope (add sub : X → X → X) (zero : X)
    (self : ∀ a, sub a a = zero)
    (chain : ∀ a b c, add (sub a b) (sub b c) = sub a c)
    (x : Nat → X) (k : Nat) :
    walk add sub zero x k = sub (x 0) (x k) := by
  induction k with
  | zero => simp [walk, self]
  | succ k ih => rw [walk, ih, chain]

-- The input can be in an oblique algebraic decomposition. The output tests
-- orthogonality, not an oblique coefficient.
theorem matching_color (input output : P → Prop)
    (inside visible : (P → Prop) → Prop)
    (span : inside input)
    (detect : ∀ B, inside B → visible B)
    (orth : ∀ B, (∀ i, B i → ¬output i) → ¬visible B) :
    ∃ i, input i ∧ output i := by
  apply Classical.byContradiction
  intro miss
  exact orth input (fun i a b => miss ⟨i, a, b⟩) (detect input span)

-- If an ideal avoids the finite list of missing colors, its restriction
-- to the entire window is contained in that of the reference ideal.
theorem finite_witness (window : List P) (base : P → Prop)
    (far sees : (P → Prop) → Prop)
    (away : ∀ I, (∀ i ∈ window, I i → base i) → far I)
    (hit : ∀ I i, i ∈ window → ¬base i → I i → sees I) :
    ∀ I, far I ∨ sees I := by
  intro I
  by_cases seen : sees I
  · exact Or.inr seen
  · left
    apply away
    intro i hi h
    exact Classical.byContradiction fun out => seen (hit I i hi out h)

#print axioms first_missing
#print axioms corrected_path
#print axioms recover_unique
#print axioms telescope
#print axioms matching_color
#print axioms finite_witness
end CountableJoin
