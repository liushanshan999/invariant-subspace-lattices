import OrbitGeoRetreat
import OrbitGeoColours

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Submodule Build OrbitInsert

variable {J X Y : Type} {d H m l : ℕ} [DecidableEq J] [Fintype J]
    (b : Basis (J × Fin d) ℂ (X → ℂ))
    (len : H+l = d) (q : Fin m → Rule J) (s t : ℂ)

theorem retreat_colours [DecidableEq X] [Fintype X] {η : ℂ} (he : η ≠ 0)
    (p : Basis (J × Fin (d+m*l)) ℂ (X ⊕ Slots J m l → ℂ))
    (same : ∀ a k, tail p a k = tail (flatBasis (frame b len q s t he)) a k)
    (I : Finset J) (ok : Respects q I) :
    (colours p I 0).map (retreat b len q s t I) ≤ colours b I 0 := by
  apply read_colours b len q s t he p same
  · intro a ha i
    rw [retreat_old]
    exact colour_le b ha 0 (mem_tail b a _ (Nat.zero_le _))
  exact retreat_star b len q s t η I _ (fun r h h' =>
    (tail_mono b _ (Nat.zero_le _)).trans (colour_le b (ok r h h') 0))

omit [DecidableEq J] [Fintype J] in
theorem pass_colours {e : ℕ} (u : Basis (J × Fin e) ℂ (Y → ℂ))
    (A : (X → ℂ) →ₗ[ℂ] (Y → ℂ))
    (h : ∀ a, (tail b a 0).map A ≤ tail u a 0) (I : Finset J) :
    (colours b I 0).map A ≤ colours u I 0 := by
  apply map_le_iff_le_comap.mpr
  apply colours_le
  intro a ha
  exact map_le_iff_le_comap.mp ((h a).trans (colour_le u ha 0))

variable {c B : ℕ} (f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ))

def diagonalIn (c B m l : ℕ) :=
  (includeOld (Dock J Y d c B) (Slots J m l)).comp
    (putEnd b f c B false + putEnd b f c B true)

def back (u : Basis (J × Fin (Length (d*c) B)) ℂ (Dock J Y d c B → ℂ))
    (h : H+l = Length (d*c) B) (q : Fin m → Rule J) (s t : ℂ) (I : Finset J) (k : Bool) :=
  (readEnd b f c B k).comp (retreat u h q s t I)

theorem back_diagonal (u : Basis (J × Fin (Length (d*c) B)) ℂ (Dock J Y d c B → ℂ))
    (h : H+l = Length (d*c) B) (I : Finset J) (k : Bool) (v : X → ℂ) :
    back b f u h q s t I k (diagonalIn b f c B m l v) = v := by
  rw [back,diagonalIn,LinearMap.comp_apply,LinearMap.comp_apply,retreat_old,
    LinearMap.add_apply,map_add,read_put,read_put]
  cases k <;> simp

theorem back_colours [DecidableEq (Dock J Y d c B)] [Fintype (Dock J Y d c B)]
    (u : Basis (J × Fin (Length (d*c) B)) ℂ (Dock J Y d c B → ℂ))
    (h : H+l = Length (d*c) B) (fit : PortsFit b f u)
    {η : ℂ} (he : η ≠ 0)
    (p : Basis (J × Fin (Length (d*c) B+m*l)) ℂ (Dock J Y d c B ⊕ Slots J m l → ℂ))
    (same : ∀ a j, tail p a j = tail (flatBasis (frame u h q s t he)) a j)
    (I : Finset J) (ok : Respects q I) :
    (colours b I 0).map (diagonalIn b f c B m l) ≤ colours p I 0 ∧
    ∀ k, (colours p I 0).map (back b f u h q s t I k) = colours b I 0 := by
  have inc : (colours b I 0).map (diagonalIn b f c B m l) ≤ colours p I 0 := by
    rintro _ ⟨v,hv,rfl⟩
    have side (k : Bool) : putEnd b f c B k v ∈ colours u I 0 :=
      pass_colours b u _ (fun a => fit.2 a k) I ⟨_,hv,rfl⟩
    exact old_colours u h q s t he p same I 0 ⟨_,add_mem (side false) (side true),rfl⟩
  refine ⟨inc,fun k => le_antisymm ?_ ?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    have hy := retreat_colours u h q s t he p same I ok
    exact pass_colours u b _ (fun a => fit.1 a k) I
      ⟨_,hy ⟨v,hv,rfl⟩,rfl⟩
  intro v hv
  exact ⟨_,inc ⟨v,hv,rfl⟩,back_diagonal b q s t f u h I k v⟩

#print axioms retreat_colours
#print axioms pass_colours
#print axioms back_diagonal
#print axioms back_colours
end OrbitRows.Splice.Geo
