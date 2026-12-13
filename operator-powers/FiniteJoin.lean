import Std

/- Finite and order-theoretic steps in finite-join.md and reflexive-finite.md.
   The separation property of the Hilbert space is an explicit hypothesis. -/
namespace FiniteJoin

variable {L X : Type}
def Inc (A B : X → Prop) := ∀ x, A x → B x

theorem finite_max (le : L → L → Prop) (join : L → L → L) (bot : L)
    (P : L → Prop) (base : P bot) (closed : ∀ a b, P a → P b → P (join a b))
    (left : ∀ a b, le a (join a b)) (right : ∀ a b, le b (join a b))
    (trans : ∀ a b c, le a b → le b c → le a c) (xs : List L) :
    ∃ a, P a ∧ ∀ i ∈ xs, P i → le i a := by
  induction xs with
  | nil => exact ⟨bot, base, by simp⟩
  | cons b xs ih =>
    obtain ⟨a, ha, hi⟩ := ih
    by_cases hb : P b
    · refine ⟨join b a, closed b a hb ha, ?_⟩
      intro i mem h
      rcases List.mem_cons.mp mem with rfl | mem'
      · exact left _ _
      · exact trans _ a _ (hi i mem' h) (right b a)
    · refine ⟨a, ha, ?_⟩
      intro i mem h
      rcases List.mem_cons.mp mem with rfl | mem'
      · exact False.elim (hb h)
      · exact hi i mem' h

theorem classify (le : L → L → Prop) (join : L → L → L) (bot : L)
    (xs : List L) (all : ∀ i, i ∈ xs) (M : L → X → Prop) (N : X → Prop)
    (zero : Inc (M bot) N)
    (closed : ∀ a b, Inc (M a) N → Inc (M b) N → Inc (M (join a b)) N)
    (left : ∀ a b, le a (join a b)) (right : ∀ a b, le b (join a b))
    (trans : ∀ a b c, le a b → le b c → le a c)
    (separate : ∀ a v, Inc (M a) N → N v → ¬M a v →
          ∃ i, ¬le i a ∧ Inc (M i) N) : ∃ a, N = M a := by
  obtain ⟨a, ha, max⟩ := finite_max le join bot (fun i => Inc (M i) N)
    zero closed left right trans xs
  refine ⟨a, ?_⟩
  funext v
  apply propext
  refine ⟨fun hv => ?_, ha v⟩
  apply Classical.byContradiction
  intro h
  obtain ⟨i, hi, sub⟩ := separate a v ha hv h
  exact hi (max i (all i) sub)

theorem matching_color (le : L → L → Prop) (a : L)
    (input output : L → Prop) (inside : Prop)
    (support : (∀ i, input i → le i a) → inside)
    (far : ¬inside) (test : ∀ i, ¬le i a → output i) :
    ∃ i, input i ∧ output i ∧ ¬le i a := by
  apply Classical.byContradiction
  intro no
  apply far
  apply support
  intro i h
  exact Classical.byContradiction fun hi => no ⟨i, h, test i hi, hi⟩

-- On a single E-coordinate, fx is the old functional applied to Xx.
-- Integer addition here serves only to express additive cancellation.
def correction (b c : Bool) (fx : Int) : Int := if b && !c then -fx else 0

theorem corrected_columns (b c : Bool) (fx : Int)
    (both : b = true → c = true → fx = 0) :
    (b = true → fx + correction b c fx = 0) ∧
    (c = true → correction b c fx = 0) := by
  cases b <;> cases c <;> simp_all [correction] <;> omega

theorem reach (d m B j : Nat) (len : 2*(d*d)+B ≤ m) (first : j < d*d) :
    j+B ≤ m-d*d ∧ m-(m-d*d) = d*d := by omega

theorem lift_exponents (d B e r : Nat) (hd : B < d)
    (he : B ≤ e) (hr : 1 ≤ r) (hr' : r ≤ B) :
    e+(d-1)*r = (e-r) + d*r ∧ B+d-1 ≤ e+(d-1)*r := by
  have step := Nat.mul_le_mul_left (d-1) hr
  rw [Nat.mul_one] at step
  have h : (d-1)*r + r = d*r := by
    rw [← Nat.succ_mul, show (d-1).succ = d by omega]
  omega

theorem good_mass (total badX badY badUnion : Nat)
    (hx : 16*badX ≤ total) (hy : 16*badY ≤ total)
    (union : badUnion ≤ badX + badY) :
    7*total ≤ 8*(total-badUnion) := by omega

-- Natural-valued budgets, e.g. after multiplying a finite dyadic
-- estimate by its common denominator. The bound is uniform in depth.
theorem branch_budget (step err rem : Nat → Nat)
    (base : err 0 = 0)
    (node : ∀ j, err (j+1) ≤ err j + step j)
    (budget : ∀ j, step j + rem (j+1) ≤ rem j) (n : Nat) :
    err n + rem n ≤ rem 0 := by
  induction n with
  | zero => simp [base]
  | succ n ih =>
    have h := node n
    have t := budget n
    omega

#print axioms finite_max
#print axioms classify
#print axioms matching_color
#print axioms corrected_columns
#print axioms reach
#print axioms lift_exponents
#print axioms good_mass
#print axioms branch_budget
end FiniteJoin
