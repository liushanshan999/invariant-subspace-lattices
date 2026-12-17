import OrbitShared

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Build
open Module Finset Layout
variable {J X Z : Type} {d : ℕ} [Fintype Z]

/-- The old change of coordinates, enlarged by the identity. -/
def extend (Z : Type) [Fintype Z] (b b' : Basis (J × Fin d) ℂ (X → ℂ)) :
    (X ⊕ Z → ℂ) ≃ₗ[ℂ] (X ⊕ Z → ℂ) :=
  (padBasis b Z).equiv (padBasis b' Z) (Equiv.refl _)

theorem extend_basis (b b' : Basis (J × Fin d) ℂ (X → ℂ)) (i : (J × Fin d) ⊕ Z) :
    extend Z b b' (padBasis b Z i) = padBasis b' Z i := by
  rw [extend, Basis.equiv_apply]
  rfl

theorem extend_old (b b' : Basis (J × Fin d) ℂ (X → ℂ))
    (S : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) (hs : ∀ i, S (b i) = b' i) (x : X → ℂ) :
    extend Z b b' (includeOld X Z x) = includeOld X Z (S x) := by
  suffices (extend Z b b').toLinearMap.comp (includeOld X Z) =
      (includeOld X Z).comp S.toLinearMap from LinearMap.congr_fun this x
  apply b.ext
  intro i
  change extend Z b b' (includeOld X Z (b i)) = includeOld X Z (S (b i))
  rw [hs,include_basis,include_basis,extend_basis]

theorem extend_new [DecidableEq X] [DecidableEq Z]
    (b b' : Basis (J × Fin d) ℂ (X → ℂ)) (z : Z) :
    extend Z b b' (unitCol (.inr z)) = unitCol (.inr z) := by
  have fresh (p : Basis (J × Fin d) ℂ (X → ℂ)) :
      padBasis p Z (.inr z) = unitCol (.inr z) := by
    rw [padBasis,Basis.map_apply]
    funext x
    cases x with
    | inl x =>
      change (p.prod (Pi.basisFun ℂ _) (.inr z)).1 x = _
      rw [Basis.prod_apply_inr_fst]
      simp [unitCol]
    | inr y =>
      change (p.prod (Pi.basisFun ℂ _) (.inr z)).2 y = _
      rw [Basis.prod_apply_inr_snd]
      simp [Pi.basisFun_apply,Pi.single_apply,unitCol]
  rw [← fresh b,extend_basis,fresh b',fresh b]

variable [Fintype J] {c : ℕ} {g u : ℝ}
variable (b b' : Basis (J × Fin d) ℂ (X → ℂ)) (A B ρ : ℂ) (n : ℕ)
  (hg : 0 < g) (hr : 1 < ‖ρ‖) (hc : d+2 < c) (hu : 0 < u)

theorem change_atom (a : J) (j i : ℕ) :
    extend _ b b' ((geometric b A B ρ n hg hr hc hu).atom a j i) =
      (geometric b' A B ρ n hg hr hc hu).atom a j i := by
  rw [atom, atom]
  split
  · split
    · rename_i hj hi
      let p : J × Fin (n+2) × Fin c := (a,⟨j,hj⟩,⟨i,hi⟩)
      let Z := Fresh J d (n+2) c
      let e := labels (J := J) (by omega : 0 < n+2) hc
      change extend Z b b' ((padBasis b Z).reindex e p) = (padBasis b' Z).reindex e p
      rw [Basis.reindex_apply,Basis.reindex_apply,extend_basis]
    · exact map_zero _
  · exact map_zero _

theorem change_h (a : J) (j i : ℕ) :
    extend _ b b' ((geometric b A B ρ n hg hr hc hu).h a j i) =
      (geometric b' A B ρ n hg hr hc hu).h a j i := by
  induction j generalizing i with
  | zero =>
    rw [Layout.h,Layout.h]
    simp only [apply_ite (extend _ b b'),map_smul,change_atom b b' A B ρ n hg hr hc hu]
    rfl
  | succ j ih =>
    rw [Layout.h,Layout.h]
    simp only [apply_ite (extend _ b b'),map_smul,map_add,ih,change_atom b b' A B ρ n hg hr hc hu]
    rfl

theorem coupled_Y {E : Type} [AddCommGroup E] [Module ℂ E] {m : ℕ}
    (l l' : Layout J E m c) (S : E ≃ₗ[ℂ] E)
    (hh : ∀ a r s, S (l.h a r s) = l'.h a r s) (v : E) :
    S (l.Y v) = l'.Y (S v) := by
  suffices S.toLinearMap.comp l.Y = l'.Y.comp S.toLinearMap from LinearMap.congr_fun this v
  apply l.chain.ext
  rintro ⟨a,j,i⟩
  rw [l.chain_eq,grid]
  change S (l.Y (l.h a j.val i.val)) = l'.Y (S (l.h a j.val i.val))
  rw [hh,l.shift a j.isLt i.isLt,l'.shift a j.isLt i.isLt]
  split_ifs <;> first | apply hh | exact map_zero _

omit [Fintype J] in
theorem coupled_D {E : Type} [AddCommGroup E] [Module ℂ E] {m : ℕ}
    (l l' : Layout J E m c) (S : E ≃ₗ[ℂ] E)
    (hh : ∀ a r s, S (l.atom a r s) = l'.atom a r s)
    (hw : ∀ r, l.width r = l'.width r) (hrho : l.ρ = l'.ρ) (v : E) :
    S (l.D v) = l'.D (S v) := by
  suffices S.toLinearMap.comp l.D = l'.D.comp S.toLinearMap from LinearMap.congr_fun this v
  apply l.base.ext
  rintro ⟨a,j,i⟩
  have hb : l.atom a j.val i.val = l.base (a,j,i) := by simp [atom,j.isLt,i.isLt]
  rw [← hb]
  change S (l.D (l.atom a j.val i.val)) = l'.D (S (l.atom a j.val i.val))
  rw [hh,l.ref_at a j.isLt i.isLt,l'.ref_at a j.isLt i.isLt,hw,hrho]
  split_ifs <;> first | apply hh | exact map_zero _ | rw [map_smul,hh]

theorem change_Y (v : X ⊕ Fresh J d (n+2) c → ℂ) :
    extend _ b b' ((geometric b A B ρ n hg hr hc hu).Y v) =
      (geometric b' A B ρ n hg hr hc hu).Y (extend _ b b' v) :=
  coupled_Y (geometric b A B ρ n hg hr hc hu) (geometric b' A B ρ n hg hr hc hu)
    (extend _ b b') (change_h b b' A B ρ n hg hr hc hu) v

theorem change_D (v : X ⊕ Fresh J d (n+2) c → ℂ) :
    extend _ b b' ((geometric b A B ρ n hg hr hc hu).D v) =
      (geometric b' A B ρ n hg hr hc hu).D (extend _ b b' v) :=
  coupled_D (geometric b A B ρ n hg hr hc hu) (geometric b' A B ρ n hg hr hc hu)
    (extend _ b b') (change_atom b b' A B ρ n hg hr hc hu) (fun _ => rfl) rfl v

/-- The two rows of estimates apply to the same operator in different
coordinates. The enlarged coordinate change fixes all new unit vectors. -/
theorem coupled_transition [Fintype X] [DecidableEq J] [DecidableEq X]
    (T T' : Op X) (S : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) (hs : ∀ i, S (b i) = b' i)
    (ht : Extends b T) (ht' : Extends b' T') (hold : Good T (3/2)) (hold' : Good T' (3/2))
    (α β r : ℂ) (hab : ‖α‖+‖β‖ ≤ 2) (hr' : 1 < ‖r‖)
    (M : ℕ) (hm : 0 < M) {ε : ℝ} (he : 0 < ε) :
    ∃ g : ℝ, ∃ hg : 0 < g, ∃ j : ℕ, ∃ u : ℝ, ∃ hu : 0 < u,
    ∃ k : ℕ, ∃ hk : d+2 < k, M ∣ k ∧
    let L := geometric b α β r j hg hr' hk hu
    let L' := geometric b' α β r j hg hr' hk hu
    let Z := Fresh J d (j+2) k
    let G := extend Z b b'
    (∀ v, G (includeOld X Z v) = includeOld X Z (S v)) ∧
    (∀ z : Z, G (unitCol (.inr z)) = unitCol (.inr z)) ∧
    (∀ v, G (L.Y v) = L'.Y (G v)) ∧
    (∀ v, G (L.D v) = L'.D (G v)) ∧
    Accurate b T α β r j hg hr' hk hu ε ∧ Accurate b' T' α β r j hg hr' hk hu ε := by
  obtain ⟨w,hw,j,v,hv,k,hk,div,data⟩ := shared b b' T T' ht ht' hold hold' α β r hab hr' M hm he
  exact ⟨w,hw,j,v,hv,k,hk,div,extend_old _ _ S hs,extend_new _ _,
    change_Y _ _ α β r j hw hr' hk hv,change_D _ _ α β r j hw hr' hk hv,data⟩

#print axioms extend_basis
#print axioms extend_old
#print axioms extend_new
#print axioms change_atom
#print axioms change_h
#print axioms coupled_Y
#print axioms coupled_D
#print axioms change_Y
#print axioms change_D
#print axioms coupled_transition
#check @coupled_transition
end OrbitRows.Build
