import OrbitBankLink
import OrbitTriWitness
import OrbitPortsBasis

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice
open Module Build Layout OrbitInsert Finset
variable {J X Y : Type} {d c L : ℕ} [Fintype J]
    (b : Basis (J × Fin d) ℂ (X → ℂ))
    (f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ))
    (C : J × Bool → ℂ) (ρ : ℂ) {g u : ℝ}
    (hg : 0 < g) (hr : 1 < ‖ρ‖) (hd : 0 < d) (hc : d+2 < c) (hu : 0 < u)

abbrev StageIndex (J Y : Type) (d c : ℕ) := Y ⊕ Extra (J × Bool) d c

def firstRead (c : ℕ) :=
  (takeEnd b f false).comp (crop Y (Extra (J × Bool) d c))

theorem last_atom (a : J) (j i : ℕ) :
    firstRead b f c ((triRow f C ρ hg hr hd hc hu (a,true)).atom (a,true) j i) = 0 := by
  rw [atom]
  split
  · rename_i hj
    split
    · rename_i hi
      let p : (J × Bool) × Fin d × Fin c := ((a,true),⟨j,hj⟩,⟨i,hi⟩)
      change firstRead b f c (triBasis f hd hc p) = _
      by_cases oldp : old d p
      · have hj0 : j = 0 := oldp.1
        have hi' : i < d := oldp.2
        subst j
        rw [show triBasis f hd hc p = includeOld Y _ (f ((a,true),⟨i,hi'⟩)) from
          tri_old f hd hc (a,true) ⟨_,hi'⟩]
        change takeEnd b f false (f ((a,true),⟨i,hi'⟩)) = _
        rw [takeEnd,Basis.constr_basis,if_neg (by simp)]
      let z : Extra (J × Bool) d c := ⟨p,oldp⟩
      have fresh : triBasis f hd hc p = padBasis f _ (.inr z) := by
        change (padBasis f _).reindex (labels hd hc) (labels hd hc (.inr z)) = _
        rw [Basis.reindex_apply,Equiv.symm_apply_apply]
      rw [fresh,firstRead,LinearMap.comp_apply]
      have hz : crop Y _ (padBasis f _ (.inr z)) = 0 := by
        rw [padBasis,Basis.map_apply]
        change (f.prod (Pi.basisFun ℂ _) (.inr z)).1 = _
        rw [Basis.prod_apply_inr_fst]
      rw [hz,map_zero]
    · exact map_zero _
  · exact map_zero _

theorem last_head (a : J) (j i : ℕ) :
    firstRead b f c ((triRow f C ρ hg hr hd hc hu (a,true)).h (a,true) j i) = 0 := by
  induction j generalizing i with
  | zero =>
    rw [Layout.h]
    split <;> simp only [map_smul,last_atom b f C ρ hg hr hd hc hu,smul_zero]
  | succ j ih =>
    rw [Layout.h]
    split <;> simp only [map_add,map_smul,ih,last_atom b f C ρ hg hr hd hc hu,smul_zero,add_zero]

theorem last_read (a : J) (i : Fin (d*c)) :
    firstRead b f c (rows f C ρ hg hr hd hc hu ((a,true),i)) = 0 := by
  obtain ⟨⟨j,k⟩,rfl⟩ := (@finProdFinEquiv d c).surjective i
  rw [rows,flat_at,stream_at (triBasis f hd hc) (triRow f C ρ hg hr hd hc hu) (fun _ => rfl)]
  exact last_head b f C ρ hg hr hd hc hu a _ _

theorem writing_depth (B : ℕ) (a : J) {t : ℂ} (ht : t ≠ 0) :
    let n := d*c
    let P := packed (rows f C ρ hg hr hd hc hu) B
    let A := shift P (patch (breaks n B) t)
    let F := (firstRead b f c).comp (crop _ (Bank J n B))
    (∀ v ∈ tail P a 0, F ((A^n) v) = 0) ∧
    ∀ i : Fin d, ∃ v ∈ tail P a 0, (A^(B+2*(n-1))) v =
      includeOld _ _ (includeOld Y _ (f ((a,true),i))) := by
  intro n P A F
  let s := rows f C ρ hg hr hd hc hu
  have hn : 0 < n := Nat.mul_pos hd (by omega)
  have h := write_positions P (breaks n B) ht F a n B hn
    (bank_read s B _ a (last_read b f C ρ hg hr hd hc hu a))
  refine ⟨?_,?_⟩
  · simpa only [Nat.sub_add_cancel hn] using h.1
  intro i
  apply h.2
  let k : Fin (d*c) := finProdFinEquiv (⟨0,hd⟩,⟨i.val,by omega⟩)
  have eq : P (a,atEnd B true k) =
      includeOld _ _ (includeOld Y _ (f ((a,true),i))) :=
    (packed_end s B a true k).trans (congrArg (includeOld _ _)
      (rows_old f C ρ hg hr hd hc hu (a,true) i))
  rw [← eq]
  apply mem_tail
  change 2*n+B ≤ n+(n+B+k.val)
  omega

#print axioms last_atom
#print axioms last_head
#print axioms last_read
#print axioms writing_depth
end OrbitRows.Splice
