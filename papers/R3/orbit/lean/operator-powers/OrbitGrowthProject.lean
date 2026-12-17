import OrbitGrowthRectangle

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Growth
open Module Layout Build OrbitInsert Submodule
variable {J X : Type} [Fintype J] [DecidableEq J] [DecidableEq X] {c d : ℕ}
  (b : Basis (J × Fin d) ℂ (X → ℂ)) (A B ρ : ℂ)
  (n : ℕ) {g u : ℝ} (hg : 0 < g) (hr : 1 < ‖ρ‖) (hc : d+2 < c) (hu : 0 < u)

theorem atom_crop (a : J) (j i : ℕ) :
    crop X _ ((geometric b A B ρ n hg hr hc hu).atom a j i) ∈ tail b a 0 := by
  by_cases hj : j < n+2
  · by_cases hi : i < c
    · let z : J × Fin (n+2) × Fin c := (a,⟨j,hj⟩,⟨i,hi⟩)
      by_cases h : Build.old d z
      · have eq : j = 0 := h.1
        have lt : i < d := h.2
        subst j
        rw [old_atom b A B ρ hg hr hc hu n a ⟨i,lt⟩]
        exact mem_tail b a ⟨i,lt⟩ (Nat.zero_le _)
      let p : Fresh J d (n+2) c := ⟨z,h⟩
      have eq : (geometric b A B ρ n hg hr hc hu).atom a j i =
          unitCol (.inr p) := standard b A B ρ hg hr hc hu p
      have hz : crop X _ (unitCol (.inr p : X ⊕ Fresh J d (n+2) c)) = 0 := by
        funext x
        change unitCol (.inr p : X ⊕ Fresh J d (n+2) c) (.inl x) = 0
        simp [unitCol]
      rw [eq,hz]
      exact zero_mem _
    rw [atom,dif_pos hj,dif_neg hi,map_zero]
    exact zero_mem _
  rw [atom,dif_neg hj,map_zero]
  exact zero_mem _

theorem head_crop (a : J) (j i : ℕ) :
    crop X _ ((geometric b A B ρ n hg hr hc hu).h a j i) ∈ tail b a 0 := by
  have col := atom_crop b A B ρ n hg hr hc hu a
  induction j generalizing i with
  | zero =>
    rw [Layout.h]
    split
    · exact col _ _
    rw [map_smul]
    exact (tail b a 0).smul_mem _ (col _ _)
  | succ j ih =>
    rw [Layout.h]
    split
    · simp only [map_add,map_smul]
      exact add_mem (add_mem ((tail b a 0).smul_mem _ (ih _))
        ((tail b a 0).smul_mem _ (ih _))) ((tail b a 0).smul_mem _ (col _ _))
    rw [map_smul]
    exact (tail b a 0).smul_mem _ (col _ _)

theorem strip_crop (a : J) :
    (tail (strip (geometric b A B ρ n hg hr hc hu)) a 0).map (crop X _) ≤ tail b a 0 := by
  apply map_le_iff_le_comap.mpr
  apply span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  obtain ⟨⟨j,k⟩,rfl⟩ := (@finProdFinEquiv (n+2) c).surjective i
  rw [strip_at]
  exact head_crop b A B ρ n hg hr hc hu a _ _

#print axioms atom_crop
#print axioms head_crop
#print axioms strip_crop
end OrbitRows.Splice.Geo.Growth
