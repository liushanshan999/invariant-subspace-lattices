import OrbitWindowsMove
import OrbitScheduleExhaust

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open OrbitRows OrbitRows.Splice Filter Topology

/-- Local estimates before numbering coordinates or choosing any common
power bounds. `Z` collects every block outside the two old copies. -/
structure Stages (X Z : ℕ → Type) [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)] where
  d : ℕ → ℕ
  grow : StrictMono d
  first : 1 < d 0
  T : ∀ n, Op (X n)
  A : ∀ n, Op (X n)
  e : ∀ n, ((X n ⊕ X n) ⊕ Z n) ≃ X (n+1)
  L : ∀ n, Op (Z n)
  w : ℕ → ℝ
  vanish : Tendsto w atTop (𝓝 0)
  dec : Antitone w
  small : w 0 ≤ 1
  η : ℝ
  pos : 0 < η
  tiny : η ≤ 1/4
  init : Good (T 0) (1/8) ∧ Good (A 0) (1/8)
  uniform : ∀ n, Good (T n) (1+η) ∧ Good (A n) (1+η)
  low : ∀ n, Stable (T (n+1)) (diag (e n) (T n) (A n) (L n)) (d n) (w n - w (n+1))
  aux : ∀ n, Stable (A (n+1)) (diag (e n) (A n) (A n) (L n)) (d n) (w n - w (n+1))
  shift : ∀ n k, 0 < k → k < d n → Good (L n ^ k) 2

namespace Stages
variable {X Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)]
    (h : Stages X Z) (s : Schedule.Segment (X 0))

def R (n : ℕ) := envelope (h.T n) (h.A n)

theorem init_bound : h.R 0 1 ≤ 1/8 := one _ _ (by norm_num) h.init

theorem single_bound (n : ℕ) : h.R n 1 ≤ 1+h.η :=
  one _ _ (add_nonneg zero_le_one h.pos.le) (h.uniform n)

theorem decrease (n : ℕ) : 0 ≤ h.w n - h.w (n+1) :=
  sub_nonneg.mpr (h.dec (Nat.le_succ n))

variable [Nonempty (X 0)]

def windows : Windows X where
  i := Schedule.coordAt h.e s
  nested := Schedule.nested h.e s
  full := Schedule.full h.e s
  T := h.T
  w := h.w
  d := h.d
  R := h.R
  L := 1+h.η
  vanish := h.vanish
  dec := h.dec
  small := h.small
  grow := h.grow.monotone
  first := h.first
  zero n := (zero (h.T n) (h.A n)).ge
  major n k hk _ := ⟨nonneg (h.T n) (h.A n) k,(controls (h.T n) (h.A n) hk).1⟩
  init := h.single_bound 0
  single n := (h.single_bound (n+1)).trans ((le_max_right _ _).trans
    (le_add_of_nonneg_right (h.decrease n)))
  power n k hk hd := power_pair (h.low n) (h.aux n) hk hd (h.shift n k hk hd) (h.decrease n)
  move n _ _ hd := move (Schedule.stepSplit h.e s n) (h.low n) hd

def copies : (h.windows s).Copies Z where
  A := h.A
  r := Schedule.stepSplit h.e s
  L := h.L
  low := h.low
  aux := h.aux
  shift := h.shift

#print axioms init_bound
#print axioms single_bound
#print axioms decrease
end Stages
end OrbitSeq
