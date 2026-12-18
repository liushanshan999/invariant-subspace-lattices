import OrbitRoundLength

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Round
open Filter

/-- The index `k` refers to round number `k+1`. The first ordinary step
is at level zero, so the initial matrix occupies window zero. -/
def ordinary : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let N := ordinary k + 1
    N + duration (small (k+1) N) (k+1 : ℕ) + (k+1)

def beginFinite (k : ℕ) := ordinary k + 1

def weight (k : ℕ) := small (k+1) (beginFinite k)

def length (k : ℕ) := duration (weight k) (k+1 : ℕ)

def beginMax (k : ℕ) := beginFinite k + length k

theorem next (k : ℕ) : ordinary (k+1) = beginMax k + (k+1) := rfl

theorem weight_pos (k : ℕ) : 0 < weight k := positive _ _

theorem weight_lt (k : ℕ) : weight k < 1 := tiny (Nat.succ_pos _) _

theorem length_pos (k : ℕ) : 0 < length k := duration_pos (weight_pos k) _

theorem order (k : ℕ) :
    ordinary k < beginFinite k ∧ beginFinite k < beginMax k ∧ beginMax k < ordinary (k+1) := by
  rw [next]
  exact ⟨Nat.lt_succ_self _,Nat.lt_add_of_pos_right (length_pos k),
    Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩

theorem ordinary_strict : StrictMono ordinary := by
  apply strictMono_nat_of_lt_succ
  intro k
  obtain ⟨a,b,c⟩ := order k
  exact (a.trans b).trans c

theorem finite_strict : StrictMono beginFinite := fun _ _ h =>
  Nat.succ_lt_succ (ordinary_strict h)

theorem max_strict : StrictMono beginMax := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact ((order k).2.2.trans (order (k+1)).1).trans (order (k+1)).2.1

theorem late :
    Tendsto ordinary atTop atTop ∧ Tendsto beginFinite atTop atTop ∧
    Tendsto beginMax atTop atTop :=
  ⟨ordinary_strict.tendsto_atTop,finite_strict.tendsto_atTop,max_strict.tendsto_atTop⟩

theorem active {k : ℕ} {p : ℝ} (hp : 1 ≤ p) (hk : p ≤ (k+1 : ℕ)) :
    let a := weight k
    let L := duration a p
    0 < a ∧ a < 1 ∧ a * 2^(beginFinite k) = (1/2:ℝ)^(k+1) ∧
    0 < L ∧ L ≤ length k ∧ 1 ≤ L * a^p ∧ L * a^p ≤ 2 :=
  ⟨weight_pos k,weight_lt k,paid _ _,duration_pos (weight_pos k) _,
    duration_mono (weight_pos k) (weight_lt k).le hk,
    mass (weight_pos k) (weight_lt k).le hp⟩

#print axioms next
#print axioms weight_pos
#print axioms weight_lt
#print axioms length_pos
#print axioms order
#print axioms ordinary_strict
#print axioms finite_strict
#print axioms max_strict
#print axioms late
#print axioms active
end OrbitSeq.Round
