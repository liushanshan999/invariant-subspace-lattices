import OrbitBatchPlan

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy OrbitRows.Splice.Geo OrbitRows.Splice.Geo.Carry Filter

/-- Extend a dependent sequence, using the prescribed initial points
through window `N` and one admissible transition at every later step. -/
theorem local_chain {E : ℕ → Type} (z : ∀ n, E n) (N : ℕ)
    (R : ∀ n, E n → E (n+1) → Prop)
    (step : ∀ n, N ≤ n → ∀ u, ∃ v, R n u v) :
    ∃ s : ∀ n, E n, s N = z N ∧ ∀ n, N ≤ n → R n (s n) (s (n+1)) := by
  let next (n : ℕ) (u : E n) : E (n+1) :=
    if h : N ≤ n then (step n h u).choose else z (n+1)
  let s : ∀ n, E n := Nat.rec (motive := E) (z 0) next
  have initial (n : ℕ) (hn : n ≤ N) : s n = z n := by
    cases n with
    | zero => rfl
    | succ n =>
      change next n (s n) = z (n+1)
      simp only [next,dif_neg (Nat.not_le.mpr hn)]
  refine ⟨s,initial N le_rfl,?_⟩
  intro n hn
  change R n (s n) (next n (s n))
  simp only [next,dif_pos hn]
  exact (step n hn (s n)).choose_spec

variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)]
    {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (Allowed : ∀ n, ((X n → ℂ) → Act (X n)) → Prop) (p : Scale)
    {i : P} (N L : ℕ) (t : ∀ j, Traces (r.cuts p) i j) (y : Space p)

theorem active_chain (zero : ∀ n, Allowed n (fun _ => 0))
    (step : ∀ n, N ≤ n → ∀ U, Allowed n U →
      ∃ V, Allowed (n+1) V ∧ d.Advance p N L t y n U V) :
    ∃ U : ∀ n, (X n → ℂ) → Act (X n), (∀ n, Allowed n (U n)) ∧
      (∀ x, U N x = 0) ∧ ∀ n, N ≤ n → d.Advance p N L t y n (U n) (U (n+1)) := by
  let E (n : ℕ) := {U // Allowed n U}
  let z (n : ℕ) : E n := ⟨_,zero n⟩
  let R (n : ℕ) (u : E n) (v : E (n+1)) := d.Advance p N L t y n u.val v.val
  have next (n : ℕ) (hn : N ≤ n) (u : E n) : ∃ v, R n u v := by
    obtain ⟨v,hv,h⟩ := step n hn u.val u.property
    exact ⟨⟨v,hv⟩,h⟩
  obtain ⟨s,hs,ht⟩ := local_chain z N R next
  refine ⟨fun n => (s n).val,fun n => (s n).property,?_,ht⟩
  intro x
  exact congrArg (fun v : E N => v.val x) hs

#print axioms local_chain
#print axioms active_chain
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
