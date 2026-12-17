import OrbitTheorem
import Mathlib.Order.CompactlyGenerated.Basic

set_option autoImplicit false
noncomputable section
namespace ThinPositive
open CompleteLattice OrbitClosed OrbitSeq Set

abbrev K (L : Type) [CompleteLattice L] := {x : L // IsCompactElement x}

variable {L : Type} [CompleteLattice L]

theorem compact_sup (x y : L) (hx : IsCompactElement x) (hy : IsCompactElement y) :
    IsCompactElement (x ⊔ y) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le] at hx hy ⊢
  intro s hn hd h
  obtain ⟨a,ha,hxa⟩ := hx s hn hd (le_sup_left.trans h)
  obtain ⟨b,hb,hyb⟩ := hy s hn hd (le_sup_right.trans h)
  obtain ⟨c,hc,hac,hbc⟩ := hd a ha b hb
  exact ⟨c,hc,sup_le (hxa.trans hac) (hyb.trans hbc)⟩

scoped instance : SemilatticeSup (K L) := Subtype.semilatticeSup compact_sup
scoped instance : OrderBot (K L) :=
  Subtype.orderBot (show IsCompactElement (⊥ : L) from fun _ _ =>
    ⟨∅, by simp, bot_le⟩)

def lower (x : L) : Idl (K L) := by
  classical
  refine ⟨fun a => decide (a.val ≤ x),?_,?_,?_⟩
  · exact decide_eq_true (show (⊥ : L) ≤ x from bot_le)
  · intro a b h hb
    exact decide_eq_true (show a.val ≤ x from le_trans (show a.val ≤ b.val from h)
      (of_decide_eq_true hb))
  · intro a b ha hb
    exact decide_eq_true (show a.val ⊔ b.val ≤ x from
      sup_le (of_decide_eq_true ha) (of_decide_eq_true hb))

theorem lower_mem (x : L) (a : K L) : (lower x).val a = true ↔ a.val ≤ x := by
  classical
  exact decide_eq_true_iff

def lub (I : Idl (K L)) : L := sSup {x : L | ∃ a : K L, I.val a = true ∧ a.val = x}

theorem lower_lub (I : Idl (K L)) : lower (lub I) = I := by
  let s := {x : L | ∃ a : K L, I.val a = true ∧ a.val = x}
  have hn : s.Nonempty := ⟨⊥,⊥,I.property.1,rfl⟩
  have hd : DirectedOn (· ≤ ·) s := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact ⟨a.val ⊔ b.val,⟨a ⊔ b,I.property.2.2 a b ha hb,rfl⟩,le_sup_left,le_sup_right⟩
  apply Subtype.ext
  funext a
  apply Bool.eq_iff_iff.mpr
  rw [lower_mem]
  constructor
  · intro h
    obtain ⟨_,⟨b,hb,rfl⟩,hab⟩ :=
      (isCompactElement_iff_le_of_directed_sSup_le L a.val).mp a.property s hn hd h
    exact I.property.2.1 a b hab hb
  · exact fun h => le_sSup (s := s) ⟨a,h,rfl⟩

variable [IsCompactlyGenerated L]

theorem below_lower (x y : L) : Below (lower x) (lower y) ↔ x ≤ y := by
  constructor
  · intro h
    exact le_iff_compact_le_imp.mpr fun c hc hcx => (lower_mem y ⟨c,hc⟩).mp
      (h ⟨c,hc⟩ ((lower_mem x ⟨c,hc⟩).mpr hcx))
  · exact fun h a ha => (lower_mem y a).mpr (((lower_mem x a).mp ha).trans h)

def idealEquiv (L : Type) [CompleteLattice L] [IsCompactlyGenerated L] : L ≃ Idl (K L) where
  toFun := lower
  invFun := lub
  left_inv x := by
    apply le_antisymm
    · rw [← below_lower, lower_lub]
      exact fun _ h => h
    · rw [← below_lower, lower_lub]
      exact fun _ h => h
  right_inv := lower_lub

theorem compact_nontrivial [Nontrivial L] : Nontrivial (K L) := by
  by_contra h
  have htb : (⊤ : L) ≤ ⊥ := by
    apply le_iff_compact_le_imp.mpr
    intro x hx _
    exact le_of_eq (congrArg Subtype.val (show (⟨x,hx⟩ : K L) = ⊥ from
      Classical.byContradiction fun hne => h ⟨⟨⟨x,hx⟩,⊥,hne⟩⟩))
  exact top_ne_bot (le_antisymm htb bot_le)

/-- The ideal coordinates are precisely the compact elements below a label.
The last equivalence includes arbitrary closed invariant sets, even the empty set. -/
def Universal (L : Type) [CompleteLattice L] : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (b : ℝ) (B : ℕ → ℕ → ℂ) (T : ∀ p, Space p →L[ℂ] Space p)
        (F : ∀ p, L → Submodule ℂ (Space p)),
      b < 1 + ε ∧ BoundedMatrix B b ∧ (∀ p, ‖T p‖ ≤ b) ∧
      (∀ p (x : Space p) r, HasSum (fun c => B r c * coord p c x) (coord p r (T p x))) ∧
      (∀ p a d, F p a ≤ F p d ↔ a ≤ d) ∧
      (∀ p (x : Space p), ∃ a : L, ∀ q : ℕ, 0 < q → ∀ N : ℕ,
        closure {y | ∃ n : ℕ, N ≤ n ∧ ((T p ^ q) ^ n) x = y} = (F p a : Set (Space p))) ∧
      (∀ p (q : ℕ), 0 < q → ∀ U : Submodule ℂ (Space p),
        (IsClosed (U : Set (Space p)) ∧ MapsTo (T p ^ q) (U : Set (Space p)) U) ↔
          ∃ a, U = F p a) ∧
      (∀ p a, ∃ x : Space p, ∀ q : ℕ, 0 < q →
        closure (range fun n : ℕ => ((T p ^ q) ^ n) x) = (F p a : Set (Space p))) ∧
      ∀ p (q : ℕ), 0 < q →
        ∃ e : {D : Set (Idl (K L)) // IsClosed D ∧ Heads.down D} ≃
          {C : Set (Space p) // IsClosed C ∧ MapsTo (T p ^ q) C C},
          (∀ D, (e D).val = {x | ∃ I ∈ D.val, x ∈ F p (lub I)}) ∧
          ∀ C, (e.symm C).val = {I | (F p (lub I) : Set (Space p)) ⊆ C.val}

theorem simultaneous (L : Type) [CompleteLattice L] [Nontrivial L] [IsCompactlyGenerated L]
    (hc : Countable {x : L // IsCompactElement x}) : Universal L := by
  intro ε he
  letI : Countable (K L) := hc
  letI : Nontrivial (K L) := compact_nontrivial
  obtain ⟨b,hb,T,B,_,H,rows,bound,entries,_,results,_⟩ := OrbitSeq.realization (K L) ε he
  refine ⟨b,B,T,fun p a => (H p).M (lower a),hb,rows,bound,matrix_action entries,?_,?_,?_,?_,?_⟩
  · exact fun p a d => ((H p).reflects _ _).trans (below_lower a d)
  · intro p x
    obtain ⟨I,hI⟩ := (results p).1 x
    refine ⟨lub I,?_⟩
    simpa only [lower_lub] using hI
  · intro p q hq U
    have classifies := ((results p).2.2 q hq).1
    constructor
    · rintro ⟨hU,hTU⟩
      obtain ⟨I,rfl⟩ := (classifies U hU).mp hTU
      exact ⟨lub I,congrArg (H p).M (lower_lub I).symm⟩
    · rintro ⟨a,rfl⟩
      have hU := (H p).limit (lower a)
      exact ⟨hU,(classifies _ hU).mpr ⟨lower a,rfl⟩⟩
  · intro p a
    obtain ⟨x,hx⟩ := ((results p).2.1 (lower a)).1.nonempty
    refine ⟨x.val, fun q hq => ?_⟩
    rw [← ((results p).2.2 q hq).2.1 (lower a)] at hx
    change Heads.orbit (T p ^ q) x.val = _ at hx
    simpa only [Heads.orbit, Nat.zero_le, true_and, Set.range] using hx
  · intro p q hq
    obtain ⟨e,hg,hr⟩ := ((results p).2.2 q hq).2.2
    exact ⟨e,by simpa only [lower_lub, Heads.gather] using hg,
      by simpa only [lower_lub, Heads.recover] using hr⟩

theorem realization (L : Type) [CompleteLattice L] [Nontrivial L] [IsCompactlyGenerated L]
    (hc : Countable {x : L // IsCompactElement x}) (p : OrbitSeq.Scale) :
    ∃ T : OrbitSeq.Space p →L[ℂ] OrbitSeq.Space p, ∃ F : L → Submodule ℂ (OrbitSeq.Space p),
      (∀ a b, F a ≤ F b ↔ a ≤ b) ∧ ∀ U : Submodule ℂ (OrbitSeq.Space p),
        (IsClosed (U : Set (OrbitSeq.Space p)) ∧ Set.MapsTo T (U : Set (OrbitSeq.Space p)) U) ↔
          ∃ a, U = F a := by
  obtain ⟨_,_,T,F,_,_,_,_,order,_,allPowers,_⟩ := simultaneous L hc 1 zero_lt_one
  exact ⟨T p,F p,order p,by simpa only [pow_one] using allPowers p 1 Nat.one_pos⟩

#print axioms compact_sup
#print axioms lower_mem
#print axioms lower_lub
#print axioms below_lower
#print axioms compact_nontrivial
#print axioms simultaneous
#print axioms realization
end ThinPositive
