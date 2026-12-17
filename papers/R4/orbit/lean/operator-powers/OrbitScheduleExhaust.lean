import OrbitScheduleCoords

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Schedule
open Filter

variable {X Z : ℕ → Type} [∀ m, Fintype (X m)] [∀ m, Fintype (Z m)]
  (e : ∀ m, (X m ⊕ X m) ⊕ Z m ≃ X (m+1)) (s : Segment (X 0))

def series : ∀ m, Segment (X m)
  | 0 => s
  | m+1 => extend (series m) (e m)

def coordAt (m : ℕ) := index (series e s m)

def stepSplit (m : ℕ) : Split (coordAt e s m) (coordAt e s (m+1)) (Z m) :=
  split (series e s m) (e m)

theorem agree (m : ℕ) (x : X m) :
    coordAt e s (m+1) (e m (.inl (.inl x))) = coordAt e s m x := (stepSplit e s m).old x

theorem padded (m : ℕ) (v : X m → ℂ) (t : (X m ⊕ X m) ⊕ Z m) :
    link (coordAt e s m) (coordAt e s (m+1)) v (e m t) =
      Sum.elim (Sum.elim v (fun _ => 0)) (fun _ => 0) t :=
  link_apply (series e s m) (e m) v t

theorem nested : Monotone (fun m => Set.range (coordAt e s m)) :=
  monotone_nat_of_le_succ (fun m => (stepSplit e s m).subset)

include e in
omit [∀ m, Fintype (X m)] [∀ m, Fintype (Z m)] in
theorem occupied [Nonempty (X 0)] (m : ℕ) : Nonempty (X m) := by
  induction m with
  | zero => infer_instance
  | succ m ih =>
    obtain ⟨x⟩ := ih
    exact ⟨e m (.inl (.inl x))⟩

include e in
theorem growing [Nonempty (X 0)] : StrictMono (fun m => Fintype.card (X m)) := by
  apply strictMono_nat_of_lt_succ
  intro m
  haveI := occupied e m
  exact larger (e m)

theorem full [Nonempty (X 0)] : Exhausts (coordAt e s) := by
  intro n
  refine eventually_atTop.2 ⟨n+1,fun m hm => ?_⟩
  exact (initial_segment (series e s m) n).mpr (lt_of_lt_of_le
    (show n < m from hm) ((growing e).id_le m))

theorem strict [Nonempty (X 0)] : StrictMono (fun m => Set.range (coordAt e s m)) := by
  intro m n hmn
  refine ⟨nested e s hmn.le,?_⟩
  intro bad
  have hn := (initial_segment (series e s n) _).mpr (growing e hmn)
  exact (lt_irrefl _) ((initial_segment (series e s m) _).mp (bad hn))

def fromIndex {Y : Type} [Fintype Y] (i : Y ↪ ℕ)
    (hi : ∀ n, n ∈ Set.range i ↔ n < Fintype.card Y) : Segment Y :=
  Equiv.ofBijective (fun x => (⟨i x,(hi _).mp ⟨x,rfl⟩⟩ : Fin (Fintype.card Y))) (by
    constructor
    · intro x y h
      exact i.injective (congrArg Fin.val h)
    intro n
    obtain ⟨x,hx⟩ := (hi n.val).mpr n.isLt
    exact ⟨x,Fin.ext hx⟩)

/-- Start from any given numbering of the initial segment. The same
permutations that describe the matrix blocks then witness all the splits. -/
theorem number [Nonempty (X 0)] (i : X 0 ↪ ℕ)
    (hi : ∀ n, n ∈ Set.range i ↔ n < Fintype.card (X 0)) :
    ∃ j : ∀ m, X m ↪ ℕ, j 0 = i ∧
      (∀ m n, n ∈ Set.range (j m) ↔ n < Fintype.card (X m)) ∧
      (∀ m, ∃ t : Split (j m) (j (m+1)) (Z m), t.e = e m) ∧
      StrictMono (fun m => Set.range (j m)) ∧ Exhausts j := by
  let a := fromIndex i hi
  exact ⟨coordAt e a,rfl,fun m => initial_segment (series e a m),
    fun m => ⟨stepSplit e a m,rfl⟩,strict e a,full e a⟩

#print axioms agree
#print axioms padded
#print axioms nested
#print axioms occupied
#print axioms growing
#print axioms full
#print axioms strict
#print axioms number
end OrbitSeq.Schedule
