import OrbitRoundClock

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Round

def Inside (j k : ℕ) := ordinary k ≤ j ∧ j < ordinary (k+1)

theorem locate (j : ℕ) : ∃ k, Inside j k := by
  induction j with
  | zero => exact ⟨0,le_rfl,ordinary_strict (Nat.lt_succ_self 0)⟩
  | succ j ih =>
    obtain ⟨k,lo,hi⟩ := ih
    by_cases h : j+1 < ordinary (k+1)
    · exact ⟨k,lo.trans (Nat.le_succ _),h⟩
    have eq : j+1 = ordinary (k+1) := le_antisymm hi (not_lt.mp h)
    exact ⟨k+1,eq.ge,eq.trans_lt (ordinary_strict (Nat.lt_succ_self _))⟩

def owner (j : ℕ) := (locate j).choose

theorem owner_spec (j : ℕ) : Inside j (owner j) := (locate j).choose_spec

theorem unique {j k : ℕ} (h : Inside j k) : owner j = k := by
  have a := owner_spec j
  have l := ordinary_strict.lt_iff_lt.mp (a.1.trans_lt h.2)
  have r := ordinary_strict.lt_iff_lt.mp (h.1.trans_lt a.2)
  exact Nat.le_antisymm (Nat.le_of_lt_succ l) (Nat.le_of_lt_succ r)

inductive Phase where
  | turn
  | finite
  | maximum
  deriving DecidableEq

def At (j k : ℕ) : Phase → Prop
  | .turn => j = ordinary k
  | .finite => beginFinite k ≤ j ∧ j < beginMax k
  | .maximum => beginMax k ≤ j ∧ j < ordinary (k+1)

def phase (j : ℕ) : Phase :=
  if j = ordinary (owner j) then .turn
  else if j < beginMax (owner j) then .finite else .maximum

theorem phase_spec (j : ℕ) : At j (owner j) (phase j) := by
  obtain ⟨lo,hi⟩ := owner_spec j
  unfold phase
  split
  · exact ‹j = ordinary (owner j)›
  split
  · exact ⟨by unfold beginFinite; omega,by assumption⟩
  exact ⟨by omega,hi⟩

theorem phase_unique {j k : ℕ} {p : Phase} (h : At j k p) :
    owner j = k ∧ phase j = p := by
  obtain ⟨a,b,c⟩ := order k
  have hk : Inside j k := by
    cases p <;> simp only [At] at h <;> unfold Inside <;> omega
  refine ⟨unique hk,?_⟩
  rw [phase,unique hk]
  cases p <;> simp only [At] at h <;> split_ifs <;> first | rfl | omega

#print axioms locate
#print axioms owner_spec
#print axioms unique
#print axioms phase_spec
#print axioms phase_unique
end OrbitSeq.Round
