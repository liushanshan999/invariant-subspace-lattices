import OrbitWriterWire

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Writer
open OrbitSeq Module OrbitInsert Build Carry
attribute [local instance] dockDec writerDec
variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    {d n : ℕ} {b : Basis (J × Fin d) ℂ (X → ℂ)}
    {G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)} {a : ℂ} {ha : a ≠ 0}
    {P : Finset J → Prop} {table : Menu b} {C A R ε ℓ : ℝ}

/-- Fix a target for each entry of the old list once the new dimension
is known, but before choosing the new chains. -/
theorem targets (p : Prepay table G ha n C A R ε) (hp : P ∅)
    (he : 0 < ε) (hl : 0 < ℓ) (c B m : ℕ) :
    let f := doubleBasis b (physical G ha)
    ∃ w : table.items → Target b P (front b f c B m), ∀ (W : Op (Y J X d c B m))
      (t : Basis (J × Fin (sizeOfStep d c B m)) ℂ (Y J X d c B m → ℂ)),
      (∀ i, delivered b P f W t (w i)) →
      ∃ N, 0 ≤ N ∧ Serves table P ℓ (route J X d c B m) G ha
        (H G ha c B m J d) (F b G ha c B m) t W B p.r (ε/3) N := by
  intro f
  have read := readers b G ha c B m p.endpts
  obtain ⟨w,hw⟩ := table.targets hp f c B m _ (change G ha c B m J d p.change)
    p.hr hl read.1 (read.2 false) (show 0 < ε/3 by positivity)
  refine ⟨w,?_⟩
  intro W t hit
  obtain ⟨N,hN,serve⟩ := hw W t hit
  refine ⟨N,hN,?_⟩
  intro j v hv l k hk g hg
  rw [← route_end b G ha c B m v]
  exact serve j v hv l k hk g hg

#print axioms targets
end OrbitRows.Splice.Geo.Writer
