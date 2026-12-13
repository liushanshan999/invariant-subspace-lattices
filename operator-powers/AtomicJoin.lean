import Std

namespace AtomicJoin

theorem interpolation_coefficient_cancellation (j : Int) :
    (j + 1) - 2*j + (j - 1) = 0 := by omega

theorem interpolation_exponent_alignment (B k h j : Nat) (hj : j < h) :
    B + (h-1-j)*k + 2*k = B + (h+1-j)*k ∧
    B + (h-j)*k + k = B + (h+1-j)*k := by
  have e : h+1-j = h-1-j+2 := by omega
  have f : h-j = h-1-j+1 := by omega
  rw [e, f, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

variable {E : Type} [Add E] [Zero E]

def iterMap (A : Nat → E → E) : Nat → E → E
  | 0 => id
  | n+1 => fun x => iterMap A n (A n x)

def telescopingCorrection (L p r : Nat → E → E) : Nat → E → E
  | 0 => fun _ => 0
  | n+1 => fun x => telescopingCorrection L p r n (p n x) + iterMap L n (r n x)

omit [Zero E] in
theorem prefix_add (L : Nat → E → E)
    (ha : ∀ i x y, L i (x+y) = L i x + L i y) (n : Nat) (x y : E) :
    iterMap L n (x+y) = iterMap L n x + iterMap L n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [iterMap, ha, ih]

-- A common ambient space allows finite rectangular maps via zero padding.
theorem corrected_product (L p r : Nat → E → E)
    (ha : ∀ i x y, L i (x+y) = L i x + L i y)
    (hl : ∀ i x, L i x = p i x + r i x)
    (hz : ∀ x : E, x + 0 = x)
    (hs : ∀ x y z : E, (x+y)+z = x+(y+z)) (n : Nat) (x : E) :
    iterMap L n x = iterMap p n x + telescopingCorrection L p r n x := by
  induction n generalizing x with
  | zero => exact (hz x).symm
  | succ n ih =>
    simp only [iterMap, telescopingCorrection]
    rw [hl, prefix_add L ha, ih (p n x), hs]

-- If a power vanishes exactly when its exponent reaches t, the k-th
-- power has threshold ceil(t/k). Both directions include the edge k > t.
theorem nilpotence_threshold (t k n : Nat) (ht : 0 < t) (hk : 0 < k) :
    t ≤ n * k ↔ (t-1) / k + 1 ≤ n := by
  rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hk]
  omega

#print axioms interpolation_coefficient_cancellation
#print axioms interpolation_exponent_alignment
#print axioms prefix_add
#print axioms corrected_product
#print axioms nilpotence_threshold

end AtomicJoin
