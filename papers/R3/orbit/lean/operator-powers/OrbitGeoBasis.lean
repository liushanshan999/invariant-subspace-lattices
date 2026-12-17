import OrbitGeoAction
import OrbitSpliceGeoWrite

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build OrbitInsert
variable {J X : Type} [DecidableEq J] [DecidableEq X] [Fintype J] [Fintype X]
    {d H m l : ℕ}
    (b b' : Basis (J × Fin d) ℂ (X → ℂ)) (len : H+l = d)
    (q : Fin m → Rule J) (s t : ℂ) {η : ℂ} (he : η ≠ 0)

def frame (he : η ≠ 0) : Basis (Blocks J d m l) ℂ (X ⊕ Slots J m l → ℂ) :=
  (padBasis b _).map (bend b len q s t η he)

theorem frame_main (a : J) (i : Fin d) :
    frame b len q s t he (.inl (a,i)) = includeOld X _ (b (a,i)) := by
  rw [frame,Basis.map_apply,← include_basis]
  exact tilt_old b len q s t η _

theorem frame_aux (a : J) (r : Fin m) (i : Fin l) :
    frame b len q s t he (.inr ((a,r),i)) = star b len q s t η a r i := by
  rw [frame,Basis.map_apply,pad_cell]
  exact tilt_cell b len q s t η a r i

theorem frame_acts {A : Op X} (ha : Extends b A) (ht : t ≠ 0) :
    Acts (frame b len q s t he) (paired A (copyOp J m l t)) t := by
  constructor
  · intro a i
    rw [frame_main,paired_old,ha]
    split <;> simp only [map_zero,frame_main]
  intro a r i
  rw [frame_aux,star_step b len q s t η ha ht]
  split <;> simp only [frame_aux]

theorem frame_change (p : Blocks J d m l) :
    extend _ b b' (frame b len q s t he p) = frame b' len q s t he p := by
  rcases p with ⟨a,i⟩|⟨⟨a,r⟩,i⟩
  · rw [frame_main,frame_main,include_basis,extend_basis,include_basis]
  rw [frame_aux,frame_aux,change_star]

/-- Order of choices: the raw shift weight, the two geometric scalings,
and finally the links. Both coordinate systems use the very same choices. -/
theorem attach {A A' : Op X} (ha : Extends b A) (ha' : Extends b' A')
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε/2 ∧ ∀ s η : ℂ, ∀ hη : η ≠ 0,
      let Z := Slots J m l
      let G := extend Z b b'
      ∃ C C' : Op (X ⊕ Z), ∃ c c' : Basis (J × Fin (d+m*l)) ℂ (X ⊕ Z → ℂ),
        Extends c C ∧ Extends c' C' ∧
        (∀ u, G (c u) = c' u) ∧ (∀ v, G (C v) = C' (G v)) ∧
        PaddedStable A C N ε ∧ PaddedStable A' C' N ε ∧
        ∀ a k, tail c a k = tail (flatBasis (frame b len q s t hη)) a k ∧
          tail c' a k = tail (flatBasis (frame b' len q s t hη)) a k := by
  obtain ⟨w,hw,lt,budget⟩ := copy_budget J m l N hε
  refine ⟨w,hw,lt,?_⟩
  intro u z hz Z G
  have nz := Complex.ofReal_ne_zero.mpr hw.ne'
  obtain ⟨C,C',c,c',e,e',f,g,r,r',tails⟩ :=
    join_blocks _ _ (frame_acts b len q u w hz ha nz) (frame_acts b' len q u w hz ha' nz)
      G (frame_change b b' len q u w hz) N (half_pos hε)
  exact ⟨C,C',c,c',e,e',f,g,stable_trans r (budget X A),stable_trans r' (budget X A'),tails⟩

#print axioms frame_main
#print axioms frame_aux
#print axioms frame_acts
#print axioms frame_change
#print axioms attach
#check @attach
end OrbitRows.Splice.Geo
