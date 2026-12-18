import OrbitAssembly

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Assembly
open OrbitSeq Build OrbitInsert Module

variable {J K X : Type} {d B m : ℕ} {p : Params} {η : ℝ}

structure Size (d B m M : ℕ) (p : Params) (η : ℝ) : Prop where
  pos : 0 < d
  gap : d+2 < p.c
  cut : B < p.c
  slope : 1 < ‖p.ρ‖
  cap : ‖p.ρ‖ ≤ 1+η
  pow : ‖p.ρ‖^d ≤ 2
  slope' : 1 < ‖p.θ‖
  cap' : ‖p.θ‖ ≤ 1+η
  pow' : ‖p.θ‖^(Growth.depth d p.c B m) ≤ 2
  room : Growth.depth d p.c B m + 2 < p.k
  div : M ∣ p.k
  lt : p.k < p.next

variable {M : ℕ}

theorem Size.large (h : Size d B m M p η) :
    d < d*p.c ∧ d*p.c ≤ Growth.depth d p.c B m ∧ Growth.depth d p.c B m < p.k :=
  ⟨(Growth.depth_lt h.pos h.gap B m).1,(Growth.depth_lt h.pos h.gap B m).2,
    (Nat.lt_add_of_pos_right (by decide : 0 < 2)).trans h.room⟩

theorem Size.grow (h : Size d B m M p η) : d < p.next :=
  ((h.large.1.trans_le h.large.2.1).trans h.large.2.2).trans h.lt

theorem Size.positive (h : Size d B m M p η) : 0 < p.k :=
  (Nat.zero_le _).trans_lt h.large.2.2

theorem Size.support (h : Size d B m M p η) {S : Finset ℕ}
    (hs : ∀ j ∈ S, B < j ∧ j < d*p.c) : S ⊆ Finset.Ico B p.next := by
  intro j hj
  obtain ⟨lo,hi⟩ := hs j hj
  exact Finset.mem_Ico.mpr ⟨lo.le,((hi.trans_le h.large.2.1).trans h.large.2.2).trans h.lt⟩

theorem head (b : Basis (J × Fin d) ℂ (X → ℂ)) (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ))
    {a : ℂ} (ha : a ≠ 0) (K : Type) (B m : ℕ) (p : Params) (x : X → ℂ) :
    includeOld _ (Last J K d B m p) (Growth.push J K (Length (d*p.c) B) m
      (Growth.both b (doubleBasis b (physical G ha)) p.c B) x) =
      Carry.oldAt (e J K X d B m p) x := by
  rw [Growth.push_physical,e,append_head,append_head,append_head,append_head,first_head]

theorem diagonal (J K : Type) [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (B m d : ℕ) (p : Params) (T A : Op X) :
    diag (e J K X d B m p) T A (L J K d B m p) =
      paired (Growth.base J K d p.c B m T A (lead J d p)) (last J K d B m p) := by
  rw [e,L,diag_append,diag_append,diag_append,diag_append,diag_first]
  rfl

local instance tailEq [DecidableEq J] [DecidableEq K] (d B m : ℕ) (p : Params) :
    DecidableEq (Tail J K d B m p) :=
  letI : DecidableEq (Growth.Track J d p.c) := inferInstance
  letI : DecidableEq (Bank J (d*p.c) B) := inferInstance
  letI : DecidableEq (K × Fin (Length (d*p.c) B)) := inferInstance
  letI : DecidableEq (Slots (J ⊕ K) m (Length (d*p.c) B)) := inferInstance
  letI : DecidableEq (Last J K d B m p) := inferInstance
  inferInstance

attribute [local instance] Growth.dockEq Growth.stepEq Growth.spaceEq

local instance newEq [DecidableEq J] [DecidableEq K] [DecidableEq X]
    (d B m : ℕ) (p : Params) : DecidableEq (New J K X d B m p) :=
  letI : DecidableEq (Growth.Space J K X d p.c B m) := Growth.spaceEq d p.c B m
  letI : DecidableEq (Last J K d B m p) := inferInstance
  inferInstance

theorem Size.shift (h : Size d B m M p η) (J K : Type)
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (j : ℕ) (hj : 0 < j) (hd : j < d) : Good ((L J K d B m p)^j) 2 := by
  have hl : Good (lead J d p ^ j) 2 := Bound.mono
    ((ref_tail_good _ _ _ _ _ h.slope.le).power j)
    ((pow_le_pow_right₀ h.slope.le hd.le).trans h.pow)
  have le := (hd.trans h.large.1).le.trans h.large.2.1
  have hr : Good (last J K d B m p ^ j) 2 := Bound.mono
    ((ref_tail_good _ _ _ _ _ h.slope'.le).power j)
    ((pow_le_pow_right₀ h.slope'.le le).trans h.pow')
  have pos : (0:ℝ) ≤ 2 := by norm_num
  letI : DecidableEq (Growth.Track J d p.c) := inferInstance
  letI : DecidableEq (Bank J (d*p.c) B) := inferInstance
  letI : DecidableEq (K × Fin (Length (d*p.c) B)) := inferInstance
  letI : DecidableEq (Slots (J ⊕ K) m (Length (d*p.c) B)) := inferInstance
  exact append_power (pad_power hj pos (pad_power hj pos (pad_power hj pos hl))) hr

#print axioms Size.large
#print axioms Size.grow
#print axioms Size.positive
#print axioms Size.support
#print axioms head
#print axioms diagonal
#print axioms Size.shift
end OrbitRows.Splice.Geo.Assembly
