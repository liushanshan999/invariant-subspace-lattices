import OrbitSpliceGeoApply
import OrbitGeoBasis

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build OrbitInsert
variable {J X E : Type} [DecidableEq J] [DecidableEq X] [Fintype J] [Fintype X]
    [AddCommGroup E] [Module ℂ E] {d H m l : ℕ}
    (b b' : Basis (J × Fin d) ℂ (X → ℂ)) (len : H+l = d) (q : Fin m → Rule J)

/-- Joint step for the writing case. The metric budget and all tail
positions are attained by the same operator, even if the last scale
is chosen after the first one and the data are highly oblique. -/
theorem attach_writer {A A' : Op X} (ha : Extends b A) (ha' : Extends b' A')
    (F : (X → ℂ) →ₗ[ℂ] E) (k n : ℕ) (hk : k ≤ H) (hn : n ≤ d)
    (prev : ∀ a, ∀ v ∈ tail b a 0, F ((A^k) v) = 0)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ t : ℝ, 0 < t ∧ t < ε/2 ∧ ∀ s η : ℂ, ∀ hη : η ≠ 0,
      let Z := Slots J m l
      let G := extend Z b b'
      ∃ C C' : Op (X ⊕ Z), ∃ c c' : Basis (J × Fin (d+m*l)) ℂ (X ⊕ Z → ℂ),
        Extends c C ∧ Extends c' C' ∧
        (∀ u, G (c u) = c' u) ∧ (∀ v, G (C v) = C' (G v)) ∧
        PaddedStable A C N ε ∧ PaddedStable A' C' N ε ∧
        Transfer A C N ∧ Transfer A' C' N ∧
        (∀ a j, tail c a j = tail (flatBasis (frame b len q s t hη)) a j ∧
          tail c' a j = tail (flatBasis (frame b' len q s t hη)) a j) ∧
        ∀ a, (∀ v ∈ tail c a 0, F (crop X _ ((C^k) v)) = 0) ∧
          (∀ y : X → ℂ, (∃ u ∈ tail b a 0, (A^n) u = y) →
            ∃ v ∈ tail c a 0, (C^n) v = includeOld X _ y) ∧
          (∀ r i, ∃ v ∈ tail c a 0, (C^n) v = star b len q s t η a r i) := by
  obtain ⟨t,ht,lt,w⟩ := attach b b' len q ha ha' N hε
  refine ⟨t,ht,lt,?_⟩
  intro s η hη Z G
  obtain ⟨C,C',c,c',e,e',f,g,v,v',tails⟩ := w s η hη
  refine ⟨C,C',c,c',e,e',f,g,v,v',?_,?_,tails,?_⟩
  · intro I a deg V r hr cost old
    exact linked_poly v hε' hr I a deg cost old
  · intro I a deg V r hr cost old
    exact linked_poly v' hε' hr I a deg cost old
  exact star_write b len q s t η ha F k hk prev (frame b len q s t hη)
    (frame_main b len q s t hη) (frame_aux b len q s t hη)
    c (fun a j => (tails a j).1) e n hn

#print axioms attach_writer
#check @attach_writer
end OrbitRows.Splice.Geo
