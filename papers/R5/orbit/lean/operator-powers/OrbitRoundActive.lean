import OrbitRoundPhase
import OrbitScheduleRounds

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Round
open Finset

def a (j : ℕ) := if phase j = .finite then weight (owner j) else 1

theorem bounds (j : ℕ) : 0 < a j ∧ a j ≤ 1 := by
  unfold a
  split
  · exact ⟨weight_pos _,(weight_lt _).le⟩
  exact ⟨zero_lt_one,le_rfl⟩

theorem turn_weight (k : ℕ) : a (ordinary k) = 1 := by
  have h : At (ordinary k) k .turn := rfl
  simp [a,(phase_unique h).2]

theorem finite_weight {j k : ℕ} (hj : beginFinite k ≤ j) (hl : j < beginFinite k + length k) :
    a j = weight k := by
  have h : At j k .finite := ⟨hj,hl⟩
  simp [a,(phase_unique h).2,(phase_unique h).1]

theorem max_weight {j k : ℕ} (hj : beginMax k ≤ j) (hl : j < beginMax k + (k+1)) :
    a j = 1 := by
  have h : At j k .maximum := ⟨hj,hl⟩
  simp [a,(phase_unique h).2]

def writes (k : ℕ) (p : ℝ) :=
  Ico (beginFinite k) (beginFinite k + duration (weight k) p)

theorem writes_spec {k : ℕ} {p : ℝ} (hp : 1 ≤ p) (hk : p ≤ (k+1 : ℕ)) :
    let L := duration (weight k) p
    (writes k p).card = L ∧
    (∀ j, j ∈ writes k p ↔ beginFinite k ≤ j ∧ j < beginFinite k + L) ∧
    (∀ j ∈ writes k p, At j k .finite ∧ a j = weight k) ∧
    1 ≤ L * weight k ^ p ∧ L * weight k ^ p ≤ 2 := by
  obtain ⟨_,_,_,_,le,h⟩ := active hp hk
  refine ⟨by simp [writes],fun _ => mem_Ico,?_,h⟩
  intro j hj
  obtain ⟨lo,hi⟩ := mem_Ico.mp hj
  have endlt := hi.trans_le (Nat.add_le_add_left le _)
  exact ⟨⟨lo,endlt⟩,finite_weight lo endlt⟩

theorem write_level {j k : ℕ} (hj : beginFinite k ≤ j) (hl : j < ordinary (k+1)) :
    j ∉ Set.range ordinary ∧ Schedule.completed ordinary j = k+1 := by
  have off : j ∉ Set.range ordinary := by
    rintro ⟨r,rfl⟩
    exact (ordinary_strict.lt_iff_lt.mp hl).not_ge
      (ordinary_strict.lt_iff_lt.mp (show ordinary k < ordinary r from hj))
  have h := Schedule.increases ordinary
  have lo := h (show ordinary k+1 ≤ j from hj)
  have hi := h hl.le
  rw [Schedule.advance,Schedule.rank ordinary ordinary_strict] at lo
  rw [Schedule.rank ordinary ordinary_strict] at hi
  exact ⟨off,le_antisymm hi lo⟩

#print axioms bounds
#print axioms turn_weight
#print axioms finite_weight
#print axioms max_weight
#print axioms writes_spec
#print axioms write_level
end OrbitSeq.Round
