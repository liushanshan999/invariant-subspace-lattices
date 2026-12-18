import OrbitGeoBasis
import OrbitRefPowerGeoResidual

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Submodule Build OrbitInsert

variable {J X : Type} {d H m l : ℕ}
    (b : Basis (J × Fin d) ℂ (X → ℂ))

/-- The sum of the suffixes of the chosen colours, in physical coordinates. -/
def colours (I : Finset J) (k : ℕ) : Submodule ℂ (X → ℂ) :=
  span ℂ {x | ∃ a ∈ I, x ∈ tail b a k}

theorem colour_le {I : Finset J} {a : J} (ha : a ∈ I) (k : ℕ) :
    tail b a k ≤ colours b I k :=
  fun _ hx => subset_span ⟨a,ha,hx⟩

theorem colours_le {I : Finset J} {k : ℕ} {L : Submodule ℂ (X → ℂ)}
    (h : ∀ a ∈ I, tail b a k ≤ L) : colours b I k ≤ L := by
  apply span_le.mpr
  rintro x ⟨a,ha,hx⟩
  exact h a ha hx

theorem colours_image {A : Op X} (ha : Extends b A) (I : Finset J) (n : ℕ) :
    (colours b I 0).map (A^n) = colours b I n := by
  have shift (a : J) : (tail b a 0).map (A^n) = tail b a n := by
    rw [tail_map b A ha,zero_add]
  apply le_antisymm
  · apply map_le_iff_le_comap.mpr
    apply colours_le
    intro a h
    rw [← map_le_iff_le_comap,shift]
    exact colour_le b h n
  apply colours_le
  intro a h
  rw [← shift]
  exact Submodule.map_mono (colour_le b h 0)

variable [DecidableEq J] [DecidableEq X] [Fintype J] [Fintype X]
    (len : H+l = d) (q : Fin m → Rule J) (s t : ℂ) {η : ℂ} (he : η ≠ 0)
    (c : Basis (J × Fin (d+m*l)) ℂ (X ⊕ Slots J m l → ℂ))
    (same : ∀ a k, tail c a k = tail (flatBasis (frame b len q s t he)) a k)

include same in
theorem old_colours (I : Finset J) (k : ℕ) :
    (colours b I k).map (includeOld X (Slots J m l)) ≤ colours c I k := by
  apply map_le_iff_le_comap.mpr
  apply colours_le
  intro a ha v hv
  exact colour_le c ha k (keep_tail _ b _ (frame_main b len q s t he) c same a k hv)

include same in
theorem participant_deep (r : Fin m) {n : ℕ} (hn : n ≤ d) :
    participantSpan b len q s t η r ≤ colours c (insert (q r).root (q r).others) n := by
  apply span_le.mpr
  rintro _ ⟨a,ha,i,rfl⟩
  apply colour_le c ha n
  rw [← frame_aux b len q s t he]
  exact copy_mem _ c same a r i hn

include same in
/-- The adjusted target has a preimage supported on precisely the allowed
family of colours. This assertion concerns the final linked operator. -/
theorem participant_power {C : Op (X ⊕ Slots J m l)} (hc : Extends c C)
    (r : Fin m) {n : ℕ} (hn : n ≤ d) {y : X ⊕ Slots J m l → ℂ}
    (hy : y ∈ participantSpan b len q s t η r) :
    ∃ v ∈ colours c (insert (q r).root (q r).others) 0, (C^n) v = y := by
  have h := participant_deep b len q s t he c same r hn hy
  rw [← colours_image c hc] at h
  exact h

include same in
theorem read_colours {Y : Type} (D : (X ⊕ Slots J m l → ℂ) →ₗ[ℂ] (Y → ℂ))
    (I : Finset J) (L : Submodule ℂ (Y → ℂ))
    (old : ∀ a ∈ I, ∀ i, D (includeOld X _ (b (a,i))) ∈ L)
    (fresh : ∀ a ∈ I, ∀ r i, D (star b len q s t η a r i) ∈ L) :
    (colours c I 0).map D ≤ L := by
  apply map_le_iff_le_comap.mpr
  apply colours_le
  intro a ha
  rw [same]
  apply span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  change D (flatBasis _ (a,i)) ∈ L
  obtain ⟨u,hu⟩ := (flatten J d m l).surjective (a,i)
  rcases u with ⟨x,z⟩ | ⟨⟨x,j⟩,z⟩
  · change (x,mainPos m l z) = (a,i) at hu
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hu
    rw [flat_main,frame_main]
    exact old x ha z
  change (x,auxPos d j z) = (a,i) at hu
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hu
  rw [flat_aux,frame_aux]
  exact fresh x ha j z

#print axioms colour_le
#print axioms colours_le
#print axioms colours_image
#print axioms old_colours
#print axioms participant_deep
#print axioms participant_power
#print axioms read_colours
end OrbitRows.Splice.Geo
