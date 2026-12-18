import OrbitBankAction
import OrbitJoint

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice
open Module Build OrbitInsert
variable {J X : Type} [Fintype J] {L : ℕ}
    (s s' : Basis ((J × Bool) × Fin L) ℂ (X → ℂ)) (B : ℕ)

theorem packed_change (p : J × Fin (Length L B)) :
    extend _ s s' (packed s B p) = packed s' B p := by
  rw [packed,packed,Basis.reindex_apply,Basis.reindex_apply,extend_basis]

theorem bank_link [Fintype X] [DecidableEq X] [DecidableEq J]
    (W W' : Op X) (h : Extends s W) (h' : Extends s' W')
    (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, ∃ ht : 0 < t, t < ε ∧
    let nz : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    let w := breaks (J := J) L B
    let Z := Bank J L B
    let G := extend Z s s'
    let A := shift (packed s B) (patch w t)
    let A' := shift (packed s' B) (patch w t)
    Extends (chain (packed s B) w nz) A ∧ Extends (chain (packed s' B) w nz) A' ∧
    (∀ v, G (A v) = A' (G v)) ∧
    Stable A (paired W 0) N ε ∧ Stable A' (paired W' 0) N ε := by
  obtain ⟨t,ht,lt,h1,h2,_,conj,p,q⟩ := joint_splice (packed s B) (packed s' B) (breaks L B)
    (extend _ s s') (packed_change s s' B) N he
  rw [unpack s B W h] at p
  rw [unpack s' B W' h'] at q
  exact ⟨t,ht,lt,h1,h2,conj,p,q⟩

theorem bank_read {E : Type} [AddCommGroup E] [Module ℂ E]
    (F : (X → ℂ) →ₗ[ℂ] E) (a : J) (kill : ∀ i, F (s ((a,true),i)) = 0)
    (j : Fin (Length L B)) (hj : L ≤ j.val) :
    (F.comp (crop X _)) (packed s B (a,j)) = 0 := by
  rw [LinearMap.comp_apply]
  by_cases h : j.val < 2*L+B
  · let i : Fin (L+B) := ⟨j.val-L,by omega⟩
    have eq : j = atBank L B i := Fin.ext (by simp only [atBank,i]; omega)
    rw [eq,packed_bank]
    have hz : crop X (Bank J L B) (padBasis s (Bank J L B) (.inr (a,i))) = 0 := by
      rw [padBasis,Basis.map_apply]
      change (s.prod (Pi.basisFun ℂ _) (.inr (a,i))).1 = _
      rw [Basis.prod_apply_inr_fst]
    rw [hz,map_zero]
  have hlen : j.val < L+(L+B+L) := j.isLt
  let i : Fin L := ⟨j.val-(2*L+B),by omega⟩
  have eq : j = atEnd B true i := Fin.ext (by change j.val = L+(L+B+i.val); unfold i; simp; omega)
  rw [eq,packed_end]
  exact kill i

#print axioms packed_change
#print axioms bank_link
#print axioms bank_read
end OrbitRows.Splice
