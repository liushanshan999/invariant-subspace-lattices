import OrbitWriterAdvanceStep

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Writer
open OrbitSeq Module OrbitInsert Build Carry
attribute [local instance] dockDec writerDec sideEq
variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    {d n c m : ℕ} {b : Basis (J × Fin d) ℂ (X → ℂ)} {T : Op X} {ht : Extends b T}
    {G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)} {a : ℂ} {ha : a ≠ 0}
    {table : Menu b} {C A R β ℓ : ℝ} {P : Finset J → Prop}
    {S : Finset ℕ} {Q : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)}
    {W Waux : Op (Y J X d c (floorBand J) m)}

/-- The polynomial lift and the active menu use the same new chains.
The sparse polynomial range lies strictly above the old band boundary. -/
theorem run_of_lift (p₀ : Prepay table G ha n C A R β)
    (t : Basis (J × Fin (sizeOfStep d c (floorBand J) m)) ℂ (Y J X d c (floorBand J) m → ℂ))
    (hc : Chart G C) (hA : 0 ≤ A) (hR : 0 ≤ R) (wa : ‖a‖ ≤ 1) (hb : 0 < β)
    (lift : Lift b T (floorBand J) S Q W Waux
      (D b ht G ha c (floorBand J) m) (D' b ht G ha c (floorBand J) m) p₀.δ)
    (hs : ∀ j ∈ S, floorBand J < j ∧ j < d*c)
    (size : d*c ≤ sizeOfStep d c (floorBand J) m)
    (comm : ∀ x, H G ha c (floorBand J) m J d (W x) =
      Waux (H G ha c (floorBand J) m J d x))
    (serve : ∃ N, 0 ≤ N ∧ Serves table P ℓ (route J X d c (floorBand J) m) G ha
      (H G ha c (floorBand J) m J d) (F b G ha c (floorBand J) m) t W (floorBand J)
      p₀.r (β/3) N) :
    ∃ A', 0 ≤ A' ∧ Advances table P ℓ True
      (route J X d c (floorBand J) m) G ha (H G ha c (floorBand J) m J d)
      (F b G ha c (floorBand J) m) t T W (floorBand J) (floorBand J) n A R A' (2*p₀.r) β := by
  let B := floorBand J
  have deg : ∀ k ∈ S, B < k ∧ k < sizeOfStep d c B m :=
    fun k hk => ⟨(hs k hk).1,(hs k hk).2.trans_le size⟩
  exact p₀.run (P := P) (L := ℓ) (on := True) (t := t) wa hc hA hR hb lift deg
    (wire b ht G ha c B m) (change G ha c B m J d p₀.change) (readers b G ha c B m p₀.endpts)
    comm (copy b ht G ha c B m) (fun _ => serve)

#print axioms run_of_lift
#check @run_of_lift
end OrbitRows.Splice.Geo.Writer
