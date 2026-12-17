import ThinTheorem

set_option autoImplicit false
noncomputable section
namespace Thin
open Set CompleteLattice ThinPositive

variable {L : Type} [CompleteLinearOrder L]

theorem compact_of_jump {a b : L} (hab : a < b) (h : ∀ c, a < c → c < b → False) :
    IsCompactElement b := by
  rw [isCompactElement_iff_le_of_directed_sSup_le]
  intro s _ _ hs
  by_contra! hn
  exact hab.not_ge (hs.trans (sSup_le fun c hc => le_of_not_gt (fun he => h c he (hn c hc))))

/-- Successively exclude the enumerated points from a nested interval.
Completeness gives a point surviving every exclusion. -/
theorem compact_between [Countable L] (a b : L) (hab : a < b) :
    ∃ c, IsCompactElement c ∧ a < c ∧ c ≤ b := by
  classical
  by_contra hn
  have split (x y : L) (hx : a ≤ x) (hy : y ≤ b) (hxy : x < y) :
      ∃ z, x < z ∧ z < y := by
    by_contra! h
    exact hn ⟨y,compact_of_jump hxy (fun z hz hz' => hz'.not_ge (h z hz)), hx.trans_lt hxy,hy⟩
  let I := {p : L × L // a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b}
  obtain ⟨e,he⟩ := exists_surjective_nat L
  have next (n : ℕ) (p : I) : ∃ q : I,
      p.val.1 ≤ q.val.1 ∧ q.val.2 ≤ p.val.2 ∧ e n ∉ Icc q.val.1 q.val.2 := by
    obtain ⟨z,hx,hy⟩ := split _ _ p.property.1 p.property.2.2 p.property.2.1
    by_cases h : e n < z
    · exact ⟨⟨(z,p.val.2),p.property.1.trans hx.le,hy,p.property.2.2⟩,hx.le,le_rfl,
        fun hm => h.not_ge hm.1⟩
    obtain ⟨w,hw,hw'⟩ := split _ _ p.property.1 (hy.le.trans p.property.2.2) hx
    exact ⟨⟨(p.val.1,w),p.property.1,hw,(hw'.le.trans hy.le).trans p.property.2.2⟩,
      le_rfl,(hw'.trans hy).le, fun hm => h (hm.2.trans_lt hw')⟩
  choose d hd using next
  let v : ℕ → I := Nat.rec ⟨(a,b),le_rfl,hab,le_rfl⟩ d
  have up : Monotone (fun n => (v n).val.1) :=
    monotone_nat_of_le_succ fun n => (hd n (v n)).1
  have down : Antitone (fun n => (v n).val.2) :=
    antitone_nat_of_succ_le fun n => (hd n (v n)).2.1
  let x := ⨆ n, (v n).val.1
  obtain ⟨n,en⟩ := he x
  apply (hd n (v n)).2.2
  rw [en]
  change x ∈ Icc (v (n+1)).val.1 (v (n+1)).val.2
  refine ⟨le_iSup (fun m => (v m).val.1) (n+1),iSup_le fun m => ?_⟩
  rcases le_total m (n+1) with h | h
  · exact (up h).trans (v (n+1)).property.2.1.le
  · exact (v m).property.2.1.le.trans (down h)

theorem chain_algebraic (L : Type) [CompleteLinearOrder L] [Countable L] :
    IsCompactlyGenerated L := by
  constructor
  intro b
  let s := {c : L | IsCompactElement c ∧ c ≤ b}
  refine ⟨s,fun _ h => h.1,le_antisymm (sSup_le fun _ h => h.2) (le_of_not_gt ?_)⟩
  intro h
  obtain ⟨c,hc,hl,hr⟩ := compact_between (sSup s) b h
  exact hl.not_ge (le_sSup (show c ∈ s from ⟨hc,hr⟩))

theorem countable_chain (L : Type) [CompleteLinearOrder L] [Countable L] [Nontrivial L] :
    Attainable L ∧ Universal L := by
  letI := chain_algebraic L
  have h := simultaneous L (by infer_instance)
  exact ⟨attainable_of_universal h,h⟩

#print axioms compact_of_jump
#print axioms compact_between
#print axioms chain_algebraic
#print axioms countable_chain
end Thin
