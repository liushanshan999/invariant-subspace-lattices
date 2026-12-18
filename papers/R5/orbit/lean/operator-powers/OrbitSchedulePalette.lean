import OrbitScheduleLabels

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Schedule
open Filter
variable {P : Type} [SemilatticeSup P] [OrderBot P]

structure Palette (P : Type) [SemilatticeSup P] [OrderBot P] where
  J : Type
  [finite : Fintype J]
  [dec : DecidableEq J]
  [inhabited : Nonempty J]
  marks : Labels P J

attribute [instance] Palette.finite Palette.dec Palette.inhabited

def Palette.start (p : Positive P) : Palette P where
  J := Unit
  marks := Labels.first p

def Palette.grow (L : Palette P) (p : Positive P) : Palette P where
  J := L.J ⊕ L.marks.Extra p
  marks := L.marks.add p

def Palette.seen (L : Palette P) := Set.range L.marks.label

variable (f : ℕ → Positive P)

def round : ℕ → Palette P
  | 0 => Palette.start (f 0)
  | r+1 => (round r).grow (f (r+1))

theorem first_card : Fintype.card (round f 0).J = 1 := Fintype.card_unit

theorem seen_next (r : ℕ) :
    (round f (r+1)).seen = insert (f (r+1)).val (round f r).seen :=
  Labels.range_add (round f r).marks (f (r+1))

theorem seen_mono : Monotone (fun r => (round f r).seen) := by
  apply monotone_nat_of_le_succ
  intro r
  change (round f r).seen ⊆ (round f (r+1)).seen
  rw [seen_next]
  exact Set.subset_insert _ _

theorem appears (r : ℕ) : (f r).val ∈ (round f r).seen := by
  cases r with
  | zero => exact ⟨(),rfl⟩
  | succ r => rw [seen_next]; exact Set.mem_insert _ _

theorem all_seen (surj : Function.Surjective f) (p : P) (hp : p ≠ ⊥) :
    ∀ᶠ r in atTop, p ∈ (round f r).seen := by
  obtain ⟨k,hk⟩ := surj ⟨p,hp⟩
  have h := appears f k
  rw [hk] at h
  exact eventually_atTop.2 ⟨k,fun _ hr => seen_mono f hr h⟩

/-- A write leaves both the type and its label map unchanged. An
ordinary transition adds a summand with at most one new element. -/
def atLevel (count : ℕ → ℕ) (m : ℕ) := round f (count m)

theorem writing {count : ℕ → ℕ} {m : ℕ} (h : count (m+1) = count m) :
    atLevel f count (m+1) = atLevel f count m := congrArg (round f) h

theorem ordinary {count : ℕ → ℕ} {m : ℕ} (h : count (m+1) = count m + 1) :
    atLevel f count (m+1) = (atLevel f count m).grow (f (count m+1)) :=
  congrArg (round f) h

theorem all_levels (surj : Function.Surjective f) {count : ℕ → ℕ}
    (cofinal : Tendsto count atTop atTop) (p : P) (hp : p ≠ ⊥) :
    ∀ᶠ m in atTop, p ∈ (atLevel f count m).seen :=
  cofinal.eventually (all_seen f surj p hp)

#print axioms first_card
#print axioms seen_next
#print axioms seen_mono
#print axioms appears
#print axioms all_seen
#print axioms writing
#print axioms ordinary
#print axioms all_levels
end OrbitSeq.Schedule
