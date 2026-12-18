import OrbitSeqLink
import OrbitVisits

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open OrbitRows OrbitLimit Filter Topology

/-- Scale-independent hypotheses on the finite matrices. The power at zero
is handled separately, since the zero extension of a finite identity is a cut. -/
structure Windows (X : ℕ → Type) [∀ m, Fintype (X m)] [∀ m, DecidableEq (X m)] where
  i : ∀ m, X m ↪ ℕ
  nested : Monotone (fun m => Set.range (i m))
  full : Exhausts i
  T : ∀ m, Op (X m)
  w : ℕ → ℝ
  d : ℕ → ℕ
  R : ℕ → ℕ → ℝ
  L : ℝ
  vanish : Tendsto w atTop (𝓝 0)
  dec : Antitone w
  small : w 0 ≤ 1
  grow : Monotone d
  first : 1 < d 0
  zero : ∀ j, 1 ≤ R j 0
  major : ∀ j k, 0 < k → k < d j → 0 ≤ R j k ∧ Good (T j ^ k) (R j k)
  init : R 0 1 ≤ L
  single : ∀ j, R (j+1) 1 ≤ max (R j 1) L + (w j - w (j+1))
  power : ∀ j c, 0 < c → c < d j → R (j+1) c ≤ max (R j c) 2 + (w j - w (j+1))
  move : ∀ j k, 0 < k → k < d j →
    let J := link (i j) (i (j+1))
    Bound (coeff (((T (j+1))^k).comp J - J.comp (T j ^ k))) (w j - w (j+1))

namespace Windows
variable {X : ℕ → Type} [∀ m, Fintype (X m)] [∀ m, DecidableEq (X m)]
    (a : Windows X)

def tower (p : Scale) : Tower (Space p) where
  P j := cut p (a.i j)
  S j := lift p (a.i j) (a.T j)
  w := a.w
  d := a.d
  R := a.R
  L := a.L
  vanish := a.vanish
  dec := a.dec
  small := a.small
  trunc := exhaust p a.i a.full
  contract j := cut_le p (a.i j)
  nested n j h x := (cut_nested p _ _ (a.nested h) x).2
  grow := a.grow
  first := a.first
  major j k hk := by
    by_cases h : k = 0
    · subst k
      rw [pow_zero]
      apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (a.zero j))
      intro x
      exact le_mul_of_one_le_left (norm_nonneg _) (a.zero j)
    obtain ⟨hb,good⟩ := a.major j k (Nat.pos_of_ne_zero h) hk
    exact power_norm _ _ _ (Nat.pos_of_ne_zero h) hb good
  init := a.init
  single := a.single
  power := a.power
  move j k hk hd := OrbitSeq.move p _ _ _ _ (a.nested (Nat.le_succ j)) k
    (sub_nonneg.mpr (a.dec (Nat.le_succ j))) (a.move j k hk hd)

theorem matrix (p : Scale) (m r c : ℕ) :
    coord p r ((a.tower p).S m (vec p c)) = entry (a.i m) (a.T m) r c :=
  entries _ _ _ _ _

def Turn (m k : ℕ) (u v : ℂ) : Prop :=
  0 < k ∧ k < a.d (m+1) ∧ a.R (m+1) k ≤ 20 ∧ ‖v‖ ≤ 2 ∧
    let J := link (a.i m) (a.i (m+1))
    Bound (coeff (((a.T (m+1))^k).comp J - J.comp (u • 1 + v • a.T m)))
      (a.w m - a.w (m+1))

theorem convert_turn (m k : ℕ) (u v : ℂ) (h : a.Turn m k u v) (p : Scale) :
    (a.tower p).Turn m k u v := by
  obtain ⟨hk,hd,hr,hv,b⟩ := h
  refine ⟨hk,hd,hr,hv,?_⟩
  intro x
  have e := step_error p _ _ _ (a.nested (Nat.le_succ m)) k _
    (sub_nonneg.mpr (a.dec (Nat.le_succ m))) b x
  change dist ((lift p _ _ ^ k) (cut p (a.i m) x))
    (u • put p (a.i m) (read p (a.i m) x) +
     v • lift p (a.i m) (a.T m) (put p (a.i m) (read p (a.i m) x))) ≤ _
  rw [lift_put,← map_smul (put p (a.i m)) u,← map_smul (put p (a.i m)) v,← map_add]
  exact e

#print axioms matrix
#print axioms convert_turn
end Windows
end OrbitSeq
