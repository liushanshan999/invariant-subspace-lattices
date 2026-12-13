import Std

/- Algebraic core of (12). A finite chain is extended by zero. The variable
   n starts at the distinguished column. `lost` represents the span of
   strictly later columns. No topology or existence of a tower is assumed. -/
namespace IrrationalStrip

def iter {V : Type} (f : V → V) : Nat → V → V
  | 0, x => x
  | n+1, x => f (iter f n x)

theorem chainIter {V : Type} (S : V → V) (v : Nat → V)
    (step : ∀ i, S (v i) = v (i+1)) (i k : Nat) :
    iter S k (v i) = v (i+k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, ih, step, Nat.add_assoc]

theorem afterExit {V : Type} (S : V → V) (v : Nat → V)
    (step : ∀ i, S (v i) = v (i+1)) (lost : V → Prop)
    (stable : ∀ x, lost x → lost (S x)) (d : Nat) (exitAt : lost (v d))
    (j : Nat) (hj : d ≤ j) : lost (v j) := by
  have aux : ∀ k, lost (v (d+k)) := by
    intro k
    induction k with
    | zero => exact exitAt
    | succ k ih =>
      have h := stable _ ih
      rw [step, Nat.add_assoc] at h
      exact h
  have h := aux (j-d)
  rwa [Nat.add_sub_of_le hj] at h

theorem slotPowers {U V : Type} [Zero U] (t : U → U) (S : V → V)
    (E : U → V) (read : V → U) (u : Nat → U) (v : Nat → V)
    (small : ∀ i, t (u i) = u (i+1)) (large : ∀ i, S (v i) = v (i+1))
    (d : Nat) (nil : ∀ i, d ≤ i → u i = 0)
    (entry : ∀ i, i < d → E (u i) = v i)
    (inside : ∀ i, i < d → read (v i) = u i)
    (lost : V → Prop) (stable : ∀ x, lost x → lost (S x))
    (exitAt : lost (v d)) (invisible : ∀ x, lost x → read x = 0)
    (i : Nat) (hi : i < d) (k : Nat) :
    read (iter S k (E (u i))) = iter t k (u i) := by
  rw [entry i hi, chainIter S v large, chainIter t u small]
  by_cases h : i+k < d
  · exact inside _ h
  · have he := Nat.le_of_not_gt h
    rw [nil _ he]
    exact invisible _ (afterExit S v large lost stable d exitAt _ he)

-- A linear read-out preserves finite sums of scalar multiples of powers.
def evaluate {C U : Type} [Zero U] [Add U] [SMul C U]
    (a : Nat → C) (seq : Nat → U) : Nat → U
  | 0 => 0
  | n+1 => evaluate a seq n + a n • seq n

theorem readPolynomial {C U V : Type} [Zero U] [Zero V] [Add U] [Add V]
    [SMul C U] [SMul C V] (read : V → U)
    (hz : read 0 = 0) (ha : ∀ x y, read (x+y) = read x + read y)
    (hs : ∀ (c : C) x, read (c • x) = c • read x)
    (a : Nat → C) (u : Nat → U) (v : Nat → V)
    (powers : ∀ k, read (v k) = u k) (n : Nat) :
    read (evaluate a v n) = evaluate a u n := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [evaluate, evaluate, ha, ih, hs, powers]

#print axioms chainIter
#print axioms afterExit
#print axioms slotPowers
#print axioms readPolynomial

end IrrationalStrip
