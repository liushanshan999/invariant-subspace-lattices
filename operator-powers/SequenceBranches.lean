import Std

namespace SequenceBranches

-- Multiply the transpose-side row by 2 to work over integers.
-- An entire low vector is handled one scalar coordinate at a time.
inductive Tree where
  | leaf : Int → Tree
  | fork : Tree → Tree → Tree → Tree

def readHead (dual : Bool) : Tree → Int
  | .leaf x => x
  | .fork a b c =>
    if dual then 2 * readHead dual a - readHead dual b + 4 * readHead dual c
    else readHead dual a + 2 * readHead dual b

def old : Nat → Int → Tree
  | 0, x => .leaf x
  | n+1, x => .fork (old n x) (.leaf 0) (.leaf 0)

def remote (dual : Bool) : Nat → Int → Tree
  | 0, x => .leaf x
  | n+1, x =>
    if dual then .fork (.leaf 0) (.leaf 0) (remote dual n x)
    else .fork (.leaf 0) (remote dual n x) (.leaf 0)

theorem oldValue (d : Bool) (n : Nat) (x : Int) :
    readHead d (old n x) = (if d then 2 else 1 : Int)^n * x := by
  induction n with
  | zero => simp [old, readHead]
  | succ n ih =>
    cases d <;> simp [old, readHead, ih, Int.pow_succ', Int.mul_assoc]

theorem remoteValue (d : Bool) (n : Nat) (x : Int) :
    readHead d (remote d n x) = (if d then 4 else 2 : Int)^n * x := by
  induction n with
  | zero => simp [remote, readHead]
  | succ n ih =>
    cases d <;> simp [remote, readHead, ih, Int.pow_succ', Int.mul_assoc]

theorem scale (a b : Int) (n : Nat) : a^n*b^n = (a*b)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ', Int.pow_succ' b, Int.pow_succ' (a*b), Int.mul_assoc,
        Int.mul_left_comm (a^n) b, ih, Int.mul_assoc]

theorem correction (d : Bool) (n : Nat) (x : Int) :
    readHead d (old n (2^n*x)) + readHead d (remote d n (-x)) = 0 := by
  rw [oldValue, remoteValue, ← Int.mul_assoc, scale]
  cases d <;> simp [Int.mul_neg] <;> omega

#print axioms oldValue
#print axioms remoteValue
#print axioms scale
#print axioms correction
end SequenceBranches
