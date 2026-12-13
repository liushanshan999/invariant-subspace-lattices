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

theorem evaluateDelta {C : Type} [Zero C] [Add C] [SMul C C] (unit : C)
    (az : ∀ c : C, c + 0 = c) (za : ∀ c : C, 0 + c = c)
    (sz : ∀ c : C, c • (0:C) = 0) (su : ∀ c : C, c • unit = c)
    (a : Nat → C) (h n : Nat) :
    evaluate a (fun k => if k = h then unit else 0) n =
      if h < n then a h else 0 := by
  induction n with
  | zero => simp [evaluate]
  | succ n ih =>
    rw [evaluate, ih]
    by_cases hn : n = h
    · subst n
      simp [su, za]
    · rw [if_neg hn, sz, az]
      split <;> split <;> first | rfl | omega

theorem polynomialCoordinateReadout {C V : Type} [Zero C] [Add C] [SMul C C]
    [Zero V] [Add V] [SMul C V] (unit : C)
    (az : ∀ c : C, c + 0 = c) (za : ∀ c : C, 0 + c = c)
    (sz : ∀ c : C, c • (0:C) = 0) (su : ∀ c : C, c • unit = c)
    (read : V → C)
    (hz : read 0 = 0) (ha : ∀ x y, read (x+y) = read x + read y)
    (hs : ∀ (c : C) x, read (c • x) = c • read x)
    (a : Nat → C) (v : Nat → V) (h : Nat)
    (powers : ∀ k, read (v k) = if k = h then unit else 0) (n : Nat) :
    read (evaluate a v n) = if h < n then a h else 0 := by
  rw [readPolynomial read hz ha hs a
      (fun k => if k = h then unit else 0) v powers n]
  exact evaluateDelta unit az za sz su a h n

-- Integer units on a fixed finite horizon, after scaling dyadic losses.
theorem refreshOrDrift (value cost remaining : Nat → Nat) (target n : Nat)
    (start : target ≤ value 0)
    (step : ∀ k, target ≤ value (k+1) ∨ value k ≤ value (k+1) + cost k)
    (budget : ∀ k, remaining (k+1) + cost k ≤ remaining k) :
    target + remaining n ≤ value n + remaining 0 := by
  have shrink : ∀ k, remaining k ≤ remaining 0 := by
    intro k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => have h := budget k; omega
  induction n with
  | zero => omega
  | succ k ih =>
    have a := budget k
    have b := shrink k
    rcases step k with h | h <;> omega

-- Once P intertwines the steps, it also intertwines every power.
theorem intertwineIter {U V : Type} (P : V → U) (t : U → U) (S : V → V)
    (comm : ∀ v, P (S v) = t (P v)) (n : Nat) (v : V) :
    P (iter S n v) = iter t n (P v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, comm, ih, iter]

theorem intertwinePolynomial {C U V : Type} [Zero U] [Zero V] [Add U] [Add V]
    [SMul C U] [SMul C V] (P : V → U) (t : U → U) (S : V → V)
    (hz : P 0 = 0) (ha : ∀ x y, P (x+y) = P x + P y)
    (hs : ∀ (c : C) v, P (c • v) = c • P v)
    (comm : ∀ v, P (S v) = t (P v)) (a : Nat → C) (n : Nat) (v : V) :
    P (evaluate a (fun k => iter S k v) n) =
      evaluate a (fun k => iter t k (P v)) n :=
  readPolynomial P hz ha hs a _ _ (fun k => intertwineIter P t S comm k v) n

-- Q goes from the newest block to the middle one; P goes to the oldest.
-- Taking both slot-1 inclusions gains exactly two powers of t.
theorem twoStepEntry {U V W : Type} (P : V → U) (Q : W → V)
    (E : U → V) (F : V → W) (t : U → U) (S : V → V) (A : W → W)
    (commP : ∀ v, P (S v) = t (P v)) (commQ : ∀ w, Q (A w) = S (Q w))
    (pe : ∀ u, P (E u) = t u) (qf : ∀ v, Q (F v) = S v)
    (k : Nat) (u : U) :
    P (Q (iter A k (F (E u)))) = iter t k (t (t u)) := by
  rw [intertwineIter Q S A commQ, intertwineIter P t S commP, qf, commP, pe]

#print axioms chainIter
#print axioms afterExit
#print axioms slotPowers
#print axioms readPolynomial
#print axioms evaluateDelta
#print axioms polynomialCoordinateReadout
#print axioms refreshOrDrift
#print axioms intertwineIter
#print axioms intertwinePolynomial
#print axioms twoStepEntry

end IrrationalStrip
