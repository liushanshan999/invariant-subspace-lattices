import OrbitSchedulePalette
import Mathlib.Data.Nat.Count

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Schedule
open Filter Finset
open scoped Classical

variable (m : ℕ → ℕ)

/-- Count only ordinary steps strictly before the given level. -/
def completed := Nat.count (fun i => i ∈ Set.range m)

theorem initial : completed m 0 = 0 := by simp [completed]

theorem increases : Monotone (completed m) := Nat.count_monotone _

theorem skip {n : ℕ} (h : n ∉ Set.range m) :
    completed m (n+1) = completed m n := Nat.count_succ_eq_count h

theorem advance (r : ℕ) :
    completed m (m r + 1) = completed m (m r) + 1 :=
  Nat.count_succ_eq_succ_count (Set.mem_range_self r)

theorem rank (hm : StrictMono m) (r : ℕ) : completed m (m r) = r := by
  have eq : (range (m r)).filter (fun x => x ∈ Set.range m) = (range r).image m := by
    ext n
    simp only [mem_filter,mem_range,Set.mem_range,mem_image]
    constructor
    · rintro ⟨lt,⟨j,rfl⟩⟩
      exact ⟨j,hm.lt_iff_lt.mp lt,rfl⟩
    rintro ⟨j,lt,rfl⟩
    exact ⟨hm lt,j,rfl⟩
  rw [completed,Nat.count_eq_card_filter_range,eq,card_image_of_injective _ hm.injective,card_range]

theorem cofinal (hm : StrictMono m) : Tendsto (completed m) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  exact eventually_atTop.2 ⟨m k,fun _ h => (rank m hm k).symm.le.trans (increases m h)⟩

variable {P : Type} [SemilatticeSup P] [OrderBot P] (f : ℕ → Positive P)

theorem scheduled (hm : StrictMono m) (surj : Function.Surjective f) :
    Fintype.card (atLevel f (completed m) 0).J = 1 ∧
    (∀ n ∉ Set.range m, atLevel f (completed m) (n+1) = atLevel f (completed m) n) ∧
    (∀ r, atLevel f (completed m) (m r) = round f r ∧
      atLevel f (completed m) (m r+1) = (round f r).grow (f (r+1))) ∧
    ∀ p : P, p ≠ ⊥ → ∀ᶠ n in atTop, p ∈ (atLevel f (completed m) n).seen := by
  refine ⟨?_,fun n hn => writing f (skip m hn),?_,all_levels f surj (cofinal m hm)⟩
  · unfold atLevel
    rw [initial]
    exact first_card f
  intro r
  unfold atLevel
  rw [advance,rank m hm]
  exact ⟨rfl,rfl⟩

#print axioms initial
#print axioms increases
#print axioms skip
#print axioms advance
#print axioms rank
#print axioms cofinal
#print axioms scheduled
end OrbitSeq.Schedule
