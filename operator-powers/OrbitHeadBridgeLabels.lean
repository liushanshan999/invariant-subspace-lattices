import OrbitHeadBridge

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette
open OrbitRows OrbitRows.Splice OrbitRows.Splice.Geo OrbitClosed Finset Filter
open scoped Classical
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} (f : a.Palette J P)

def Present (n : ℕ) (u : P) : Prop := u = ⊥ ∨ ∃ j : J n, f.label n j = u

theorem present_late (u : P) : ∀ᶠ m in atTop, f.Present (m+1) u := by
  by_cases hu : u = ⊥
  · exact Eventually.of_forall fun _ => Or.inl hu
  obtain ⟨n,hn⟩ := f.full u hu
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨j,_,hj⟩ := mem_map.mp (f.grow (Nat.le_succ_of_le hm) hn)
  exact Or.inr ⟨j,hj⟩

/-- A bottom endpoint has no label, and repeated endpoints need only one.
The resulting nonempty set forces every label below the join. -/
theorem pair_forces (m : ℕ) (j : J m) (u v : P)
    (h : f.label m j ≤ u ⊔ v) (hu : f.Present (m+1) u) (hv : f.Present (m+1) v) :
    ∃ S : Finset (J (m+1)), S.Nonempty ∧
      (∀ z ∈ S, f.label (m+1) z = u ∨ f.label (m+1) z = v) ∧
      ∀ I : Idl P, (∀ k ∈ S, I.val (f.label (m+1) k) = true) →
        I.val (f.label m j) = true := by
  let S := univ.filter fun z => f.label (m+1) z = u ∨ f.label (m+1) z = v
  have mem (z : J (m+1)) : z ∈ S ↔ f.label (m+1) z = u ∨ f.label (m+1) z = v := by
    simp [S]
  have ne : S.Nonempty := by
    rcases hu with hu|⟨z,hz⟩
    · rcases hv with hv|⟨z,hz⟩
      · rw [hu,hv,sup_idem] at h
        exact (f.nonzero m j (le_bot_iff.mp h)).elim
      exact ⟨z,(mem z).mpr (Or.inr hz)⟩
    exact ⟨z,(mem z).mpr (Or.inl hz)⟩
  refine ⟨S,ne,fun z hz => (mem z).mp hz,?_⟩
  intro I hi
  refine I.property.2.1 _ _ h (I.property.2.2 u v ?_ ?_)
  · rcases hu with hu|⟨z,hz⟩
    · rw [hu]; exact I.property.1
    exact hz ▸ hi z ((mem z).mpr (Or.inl hz))
  rcases hv with hv|⟨z,hz⟩
  · rw [hv]; exact I.property.1
  exact hz ▸ hi z ((mem z).mpr (Or.inr hz))

/-- The finite colour relation needed at an ordinary step. -/
def Relations (n : ℕ) (δ : ℝ) : Prop :=
  ∀ (j : J n) (S : Finset (J (n+1))), S.Nonempty →
    (∀ I : Idl P, (∀ k ∈ S, I.val (f.label (n+1) k) = true) → I.val (f.label n j) = true) →
    ∃ E : (X n → ℂ) →ₗ[ℂ] (X (n+1) → ℂ), Bound (coeff E) δ ∧
      ∀ v ∈ tail (f.basis n) j 0,
        link (a.i n) (a.i (n+1)) v + E v ∈ colours (f.basis (n+1)) S 0

#print axioms present_late
#print axioms pair_forces
end OrbitSeq.Windows.Palette
