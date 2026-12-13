import Std

/- Sequential form of §9 of orbit-join.md. The two convergence relations,
   closed graph, approximation in the fibres and compactness are inputs.
   Also: finite-cover extraction given strict rank drop on intersections.
   There is no Hilbert or Banach space construction in this file. -/
namespace OrbitJoin

variable {X I : Type}

def StrictMonoNat (s : Nat → Nat) := ∀ m n, m < n → s m < s n

def Closed (lim : (Nat → X) → X → Prop) (S : X → Prop) : Prop :=
  ∀ u x, (∀ n, S (u n)) → lim u x → S x

def gather (M : I → X → Prop) (D : I → Prop) (x : X) : Prop :=
  ∃ i, D i ∧ M i x

def recover (M : I → X → Prop) (C : X → Prop) (i : I) : Prop :=
  ∀ x, M i x → C x

theorem closed_gather (lx : (Nat → X) → X → Prop) (li : (Nat → I) → I → Prop)
    (M : I → X → Prop) (D : I → Prop)
    (compact : ∀ v, ∃ (s : Nat → Nat) (i : I), StrictMonoNat s ∧ li (v ∘ s) i)
    (subseq : ∀ u x s, lx u x → StrictMonoNat s → lx (u ∘ s) x)
    (graph : ∀ u v x i, lx u x → li v i → (∀ n, M (v n) (u n)) → M i x)
    (closedD : Closed li D) : Closed lx (gather M D) := by
  intro u x hu hx
  have choose : ∀ n, ∃ i, D i ∧ M i (u n) := hu
  let v : Nat → I := fun n => Classical.choose (choose n)
  have hv : ∀ n, D (v n) ∧ M (v n) (u n) := fun n => Classical.choose_spec (choose n)
  obtain ⟨s,i,hs,hi⟩ := compact v
  exact ⟨i, closedD _ _ (fun n => (hv (s n)).1) hi,
    graph _ _ _ _ (subseq u x s hx hs) hi (fun n => (hv (s n)).2)⟩

theorem closed_recover (lx : (Nat → X) → X → Prop) (li : (Nat → I) → I → Prop)
    (M : I → X → Prop) (C : X → Prop)
    (approx : ∀ v i x, li v i → M i x → ∃ u, lx u x ∧ ∀ n, M (v n) (u n))
    (closedC : Closed lx C) : Closed li (recover M C) := by
  intro v i hv hi x hx
  obtain ⟨u,hu,hm⟩ := approx v i x hi hx
  exact closedC _ _ (fun n => hv n (u n) (hm n)) hu

theorem recover_gather (M : I → X → Prop) (D : I → Prop)
    (gen : ∀ i, ∃ x, M i x ∧ ∀ j, M j x → ∀ y, M i y → M j y)
    (down : ∀ i j, (∀ y, M i y → M j y) → D j → D i) :
    recover M (gather M D) = D := by
  funext i
  apply propext
  constructor
  · intro h
    obtain ⟨x,hx,hg⟩ := gen i
    obtain ⟨j,hj,hjx⟩ := h x hx
    exact down i j (hg j hjx) hj
  · exact fun hi x hx => ⟨i,hi,hx⟩

theorem gather_recover (M : I → X → Prop) (C : X → Prop)
    (orbit : X → X → Prop)
    (invariant : ∀ x y, C x → orbit x y → C y)
    (refl : ∀ x, orbit x x)
    (shape : ∀ x, ∃ i, ∀ y, orbit x y ↔ M i y) :
    gather M (recover M C) = C := by
  funext x
  apply propext
  constructor
  · rintro ⟨i,hi,hx⟩
    exact hi x hx
  · intro hx
    obtain ⟨i,h⟩ := shape x
    exact ⟨i,fun y hy => invariant x y hx ((h y).mpr hy),(h x).mp (refl x)⟩

-- In the distributive case W is the current intersection, H j is V_J,
-- and witnesses are the test vectors at which evaluation is nonzero.
theorem cover_by_rank {J : Type}
    (H : J → X → Prop) (witness : I → X → Prop) (covers : J → I → Prop)
    (rank : (X → Prop) → Nat) (space : (X → Prop) → Prop)
    (inter : ∀ W j, space W → space (fun x => W x ∧ H j x))
    (drop : ∀ W j x, space W → W x → ¬H j x →
      rank (fun y => W y ∧ H j y) < rank W)
    (escape : ∀ i x, witness i x → ∃ j, ¬H j x)
    (detect : ∀ i x j, witness i x → ¬H j x → covers j i)
    (n : Nat) (W : X → Prop) (hw : space W) (hn : rank W ≤ n) :
    ∃ js : List J, js.length ≤ n ∧
      ∀ i x, witness i x → W x → ∃ j ∈ js, covers j i := by
  induction n generalizing W with
  | zero =>
    refine ⟨[], Nat.le_refl 0, ?_⟩
    intro i x hx h
    obtain ⟨j,hj⟩ := escape i x hx
    have := drop W j x hw h hj
    omega
  | succ n ih =>
    by_cases existsWitness : ∃ i x, witness i x ∧ W x
    · obtain ⟨i,x,hx,h⟩ := existsWitness
      obtain ⟨j,hj⟩ := escape i x hx
      have lt := drop W j x hw h hj
      obtain ⟨js,hs,hit⟩ := ih _ (inter W j hw) (by omega)
      refine ⟨j :: js, Nat.succ_le_succ hs, ?_⟩
      intro k y hy hwy
      by_cases hmem : H j y
      · obtain ⟨l,hl,hc⟩ := hit k y hy ⟨hwy,hmem⟩
        exact ⟨l, List.mem_cons_of_mem _ hl, hc⟩
      · exact ⟨j, List.mem_cons_self, detect k y j hy hmem⟩
    · refine ⟨[], Nat.zero_le _, ?_⟩
      intro i x hx h
      exact (existsWitness ⟨i,x,hx,h⟩).elim

#print axioms closed_gather
#print axioms closed_recover
#print axioms recover_gather
#print axioms gather_recover
#print axioms cover_by_rank

end OrbitJoin
