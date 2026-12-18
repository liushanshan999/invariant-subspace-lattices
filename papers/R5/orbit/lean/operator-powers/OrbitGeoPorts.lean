import OrbitBankWrite

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build Layout OrbitInsert Submodule
variable {J X Y : Type} {d c : ℕ} [Fintype J]
    (b : Basis (J × Fin d) ℂ (X → ℂ))
    (f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ))
    (C : J × Bool → ℂ) (ρ : ℂ) {g u : ℝ}
    (hg : 0 < g) (hr : 1 < ‖ρ‖) (hd : 0 < d) (hc : d+2 < c) (hu : 0 < u)

def port (c : ℕ) (k : Bool) :=
  (takeEnd b f k).comp (crop Y (Extra (J × Bool) d c))

theorem read_atom (a : J) (k h : Bool) (j i : ℕ) :
    port b f c k ((triRow f C ρ hg hr hd hc hu (a,h)).atom (a,h) j i) ∈ tail b a 0 := by
  rw [atom]
  split
  · rename_i hj
    split
    · rename_i hi
      let p : (J × Bool) × Fin d × Fin c := ((a,h),⟨j,hj⟩,⟨i,hi⟩)
      change port b f c k (triBasis f hd hc p) ∈ _
      by_cases e : old d p
      · have hj0 : j = 0 := e.1
        have hi' : i < d := e.2
        subst j
        rw [show triBasis f hd hc p = includeOld Y _ (f ((a,h),⟨i,hi'⟩)) from
          tri_old f hd hc (a,h) ⟨_,hi'⟩]
        change takeEnd b f k (f ((a,h),⟨i,hi'⟩)) ∈ _
        rw [takeEnd,Basis.constr_basis]
        split
        · exact mem_tail b a _ (Nat.zero_le _)
        exact zero_mem _
      let z : Extra (J × Bool) d c := ⟨p,e⟩
      have fresh : triBasis f hd hc p = padBasis f _ (.inr z) := by
        change (padBasis f _).reindex (labels hd hc) (labels hd hc (.inr z)) = _
        rw [Basis.reindex_apply,Equiv.symm_apply_apply]
      rw [fresh,port,LinearMap.comp_apply]
      have hz : crop Y _ (padBasis f _ (.inr z)) = 0 := by
        rw [padBasis,Basis.map_apply]
        change (f.prod (Pi.basisFun ℂ _) (.inr z)).1 = _
        rw [Basis.prod_apply_inr_fst]
      rw [hz,map_zero]
      exact zero_mem _
    · rw [map_zero]; exact zero_mem _
  · rw [map_zero]; exact zero_mem _

theorem read_head (a : J) (k h : Bool) (j i : ℕ) :
    port b f c k ((triRow f C ρ hg hr hd hc hu (a,h)).h (a,h) j i) ∈ tail b a 0 := by
  have col := read_atom b f C ρ hg hr hd hc hu a k h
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

theorem read_row (a : J) (k h : Bool) (i : Fin (d*c)) :
    port b f c k (rows f C ρ hg hr hd hc hu ((a,h),i)) ∈ tail b a 0 := by
  obtain ⟨⟨j,n⟩,rfl⟩ := (@finProdFinEquiv d c).surjective i
  rw [rows,flat_at,stream_at (triBasis f hd hc) (triRow f C ρ hg hr hd hc hu) (fun _ => rfl)]
  exact read_head b f C ρ hg hr hd hc hu a k h _ _

#print axioms read_atom
#print axioms read_head
#print axioms read_row
end OrbitRows.Splice.Geo
