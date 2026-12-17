import OrbitGrowth
import OrbitGeoColours

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Growth
open Module Build OrbitInsert Submodule

variable {J X : Type} {d : ℕ} (K : Type) [Fintype K]
    (b b' : Basis (J × Fin d) ℂ (X → ℂ))

theorem old_tail (a : J) (k : ℕ) :
    (tail b a k).map (includeOld X (K × Fin d)) = tail (lifted K b) (.inl a) k := by
  apply le_antisymm
  · apply map_le_iff_le_comap.mpr
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change includeOld X (K × Fin d) (b (a,i)) ∈ tail (lifted K b) (.inl a) k
    rw [← old]
    exact mem_tail _ _ _ hi
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨_,mem_tail b a _ hi,(old K b a i).symm⟩

theorem read_colours (I : Finset (J ⊕ K)) (A : Finset J)
    (h : ∀ a, Sum.inl a ∈ I ↔ a ∈ A) (k : ℕ) :
    (colours (lifted K b) I k).map (crop X _) ≤ colours b A k := by
  apply map_le_iff_le_comap.mpr
  apply colours_le
  rintro (a|a) ha
  · rw [← old_tail]
    rintro _ ⟨x,hx,rfl⟩
    exact colour_le b ((h a).mp ha) k hx
  apply span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  change crop X _ (lifted K b (.inr a,i)) ∈ colours b A k
  rw [extra]
  exact zero_mem _

variable [Fintype X] [Fintype J] [DecidableEq K] [DecidableEq X]

/-- The old weights are untouched. The new colours have equal length,
and the chart change is the identity on the entire new coordinate block. -/
theorem step {A A' : Op X} (ha : Extends b A) (ha' : Extends b' A')
    (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    let V := K × Fin d
    let G := extend V b b'
    ∃ C C' : Op (X ⊕ V), ∃ p p' : Basis ((J ⊕ K) × Fin d) ℂ (X ⊕ V → ℂ),
      Extends p C ∧ Extends p' C' ∧
      (∀ i, G (p i) = p' i) ∧ (∀ v, G (C v) = C' (G v)) ∧
      PaddedStable A C N ε ∧ PaddedStable A' C' N ε ∧
      ∀ a k, tail p a k = tail (lifted K b) a k ∧
        tail p' a k = tail (lifted K b') a k := by
  intro V G
  obtain ⟨t,ht,_,h,h',g,g',v,v'⟩ :=
    joint_splice _ _ (breaks K) G (change K b b') N he
  rw [equation K b ha] at v
  rw [equation K b' ha'] at v'
  exact ⟨_,_,_,_,h,h',g,g',v,v',fun a k => ⟨same_tail _ _ _ a k,same_tail _ _ _ a k⟩⟩

#print axioms old_tail
#print axioms read_colours
#print axioms step
end OrbitRows.Splice.Geo.Growth
