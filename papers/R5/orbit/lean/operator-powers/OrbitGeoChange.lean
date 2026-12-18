import OrbitGeoDock

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build OrbitInsert
variable {J X Y Z : Type} [Fintype Z] {d c B : ℕ}

theorem extend_chart (b b' : Basis (J × Fin d) ℂ (X → ℂ)) (S : Op X)
    (h : ∀ i, S (b i) = b' i) :
    (extend Z b b').toLinearMap = paired S LinearMap.id := by
  apply (padBasis b Z).ext
  intro i
  rw [LinearEquiv.coe_coe,extend_basis]
  cases i with
  | inl i => rw [← include_basis,← include_basis,paired_old,h]
  | inr z =>
    rw [padBasis,padBasis,Basis.map_apply,Basis.map_apply]
    change Sum.elim (b'.prod (Pi.basisFun ℂ Z) (.inr z)).1
        (b'.prod (Pi.basisFun ℂ Z) (.inr z)).2 =
      Sum.elim (S (b.prod (Pi.basisFun ℂ Z) (.inr z)).1)
        (b.prod (Pi.basisFun ℂ Z) (.inr z)).2
    rw [Basis.prod_apply_inr_fst,Basis.prod_apply_inr_fst,map_zero,
      Basis.prod_apply_inr_snd,Basis.prod_apply_inr_snd]

variable [Fintype J] (f f' : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ))

def ChartsFit (u u' : Basis (J × Fin (Length (d*c) B)) ℂ (Dock J Y d c B → ℂ)) : Prop :=
  ∀ (S : Op Y), (∀ i, S (f i) = f' i) → ∀ i,
    paired (paired S LinearMap.id) LinearMap.id (u i) = u' i

theorem charts_fit (C : J × Bool → ℂ) (ρ : ℂ) {g u : ℝ}
    (hg : 0 < g) (hr : 1 < ‖ρ‖) (hd : 0 < d) (hc : d+2 < c) (hu : 0 < u)
    (B : ℕ) {t : ℂ} (ht : t ≠ 0) :
    ChartsFit f f'
      (chain (packed (rows f C ρ hg hr hd hc hu) B) (breaks (d*c) B) ht)
      (chain (packed (rows f' C ρ hg hr hd hc hu) B) (breaks (d*c) B) ht) := by
  intro S hs i
  let p := rows f C ρ hg hr hd hc hu
  let p' := rows f' C ρ hg hr hd hc hu
  have eq : ∀ j, paired S LinearMap.id (p j) = p' j := by
    rintro ⟨a,k⟩
    rw [← extend_chart f f' S hs]
    unfold p p'
    rw [rows_power,rows_power]
    have e := propagate (extend (Extra (J × Bool) d c) f f').toLinearMap
      _ _ (tri_change f f' ρ hg hr hd hc hu C) k.val
      (includeOld Y _ (f (a,⟨0,hd⟩)))
    simp only [LinearEquiv.coe_coe,include_basis,extend_basis] at e
    rw [include_basis,include_basis]
    exact e
  rw [← extend_chart p p' _ eq]
  exact match_chain _ _ _ ht _ (packed_change p p' B) i

#print axioms extend_chart
#print axioms charts_fit
end OrbitRows.Splice.Geo
