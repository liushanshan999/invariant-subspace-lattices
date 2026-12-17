import OrbitRefPowerGeoResidual

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Finset

/-- Choose preimages once on the coordinate vectors. Their extension is a
linear map on all inputs, still taking its values in the prescribed lane. -/
theorem linear_preimages {Y : Type} {l n : ℕ} (C : Op Y)
    (L : Submodule ℂ (Y → ℂ)) (g : Fin l → Y → ℂ)
    (h : ∀ i, ∃ v ∈ L, (C^n) v = g i) :
    ∃ D : (Fin l → ℂ) →ₗ[ℂ] (Y → ℂ), LinearMap.range D ≤ L ∧
      (C^n).comp D = (Pi.basisFun ℂ _).constr ℂ g := by
  choose v hv hpow using h
  let e := Pi.basisFun ℂ (Fin l)
  refine ⟨e.constr ℂ v,?_,?_⟩
  · rw [← Submodule.map_top,← e.span_eq]
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change e.constr ℂ v (e i) ∈ L
    rw [Basis.constr_basis]
    exact hv i
  apply e.ext
  intro i
  change (C^n) (e.constr ℂ v (e i)) = e.constr ℂ g (e i)
  rw [Basis.constr_basis,Basis.constr_basis,hpow]

variable {J X : Type} [DecidableEq J] [DecidableEq X] {d H l m : ℕ}
  (b : Basis (J × Fin d) ℂ (X → ℂ)) (len : H+l = d)
  (q : Fin m → Rule J) (s t η : ℂ)

def starMap (a : J) (r : Fin m) : (Fin l → ℂ) →ₗ[ℂ] (X ⊕ Slots J m l → ℂ) :=
  (Pi.basisFun ℂ _).constr ℂ (star b len q s t η a r)

theorem crop_cell (a : J) (r : Fin m) (v : Fin l → ℂ) :
    OrbitInsert.crop X _ (putCell X a r v) = 0 := by
  suffices (OrbitInsert.crop X _).comp (putCell X a r) =
      (0 : (Fin l → ℂ) →ₗ[ℂ] (X → ℂ)) from LinearMap.congr_fun this v
  apply (Pi.basisFun ℂ _).ext
  intro i
  rw [LinearMap.comp_apply,putCell,Basis.constr_basis]
  funext x
  change unitCol (.inr ((a,r),i) : X ⊕ Slots J m l) (.inl x) = 0
  simp [unitCol]

theorem star_sum (r : Fin m) :
    ∑ a ∈ insert (q r).root (q r).others, starMap b len q s t η a r =
      (includeOld X _).comp (intoTail b len s t (q r).src) +
        η • putCell X (q r).root r := by
  apply (Pi.basisFun ℂ (Fin l)).ext
  intro i
  simp only [LinearMap.sum_apply,starMap,LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.smul_apply,intoTail,putCell,Basis.constr_basis]
  rw [sum_insert (q r).separate,offset]

variable {n : ℕ} (C : Op (X ⊕ Slots J m l))
  (L : J → Submodule ℂ (X ⊕ Slots J m l → ℂ))

/-- The preimage operators depend on the linked shift, not on the target.
The same family reconstructs every source suffix, rule by rule. -/
theorem star_prelift (hs : s ≠ 0) (ht : t ≠ 0)
    (h : ∀ a r i, ∃ v ∈ L a, (C^n) v = star b len q s t η a r i) :
    ∃ D : J → Fin m → (X → ℂ) →ₗ[ℂ] (X ⊕ Slots J m l → ℂ),
      (∀ a r, LinearMap.range (D a r) ≤ L a) ∧
      ∀ r, ∀ x ∈ tail b (q r).src H,
        (C^n) (∑ a ∈ insert (q r).root (q r).others, D a r x) =
          includeOld X _ x + η • putCell X (q r).root r
            (tailRead b len s t (q r).src x) := by
  choose P hp hpw using fun a r =>
    linear_preimages C (L a) (star b len q s t η a r) (h a r)
  refine ⟨fun a r => (P a r).comp (tailRead b len s t (q r).src),?_,?_⟩
  · rintro a r _ ⟨x,rfl⟩
    exact hp a r ⟨_,rfl⟩
  intro r x hx
  let z := tailRead b len s t (q r).src x
  have hz (a : J) : (C^n) (P a r z) = starMap b len q s t η a r z :=
    LinearMap.congr_fun (hpw a r) z
  change (C^n) (∑ a ∈ insert (q r).root (q r).others, P a r z) = _
  rw [map_sum]
  simp only [hz,← LinearMap.sum_apply,star_sum,LinearMap.add_apply,
    LinearMap.comp_apply,LinearMap.smul_apply]
  rw [show intoTail b len s t (q r).src z = x from into_from b len s t hs ht _ _ hx]

/-- Choose the residual scale before the links. Only the error needs a
uniform row and column bound; no such bound is asserted for the preimages. -/
theorem bounded_starlift [Fintype J] [Fintype X] (hs : s ≠ 0) (ht : t ≠ 0)
    {U : Type} [Fintype U] [DecidableEq U]
    (P : Fin m → (U → ℂ) →ₗ[ℂ] (X → ℂ)) {δ : ℝ} (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < δ ∧
    ∃ E : Fin m → (U → ℂ) →ₗ[ℂ] (X ⊕ Slots J m l → ℂ),
      (∀ r, Bound (fun u => E r (unitCol u)) δ) ∧
      (∀ r v, OrbitInsert.crop X _ (E r v) = 0) ∧
      ∀ (C : Op (X ⊕ Slots J m l)) (L : J → Submodule ℂ (X ⊕ Slots J m l → ℂ))
        (n : ℕ), (∀ a r i, ∃ v ∈ L a, (C^n) v = star b len q s t η a r i) →
        ∃ D : J → Fin m → (U → ℂ) →ₗ[ℂ] (X ⊕ Slots J m l → ℂ),
          (∀ a r, LinearMap.range (D a r) ≤ L a) ∧
          ∀ r v, P r v ∈ tail b (q r).src H →
            (C^n) (∑ a ∈ insert (q r).root (q r).others, D a r v) =
              includeOld X _ (P r v) + E r v := by
  let F := fun r : Fin m => (putCell X (q r).root r).comp
    ((tailRead b len s t (q r).src).comp (P r))
  obtain ⟨w,hw,lt,h⟩ := common_scale F hd
  refine ⟨w,hw,lt,fun r => (w:ℂ) • F r,h,?_,?_⟩
  · intro r v
    rw [LinearMap.smul_apply,map_smul]
    unfold F
    rw [LinearMap.comp_apply,crop_cell,smul_zero]
  intro A K k ha
  obtain ⟨D,hD,hpow⟩ := star_prelift b len q s t w A K hs ht ha
  refine ⟨fun a r => (D a r).comp (P r),?_,fun r v hv => hpow r (P r v) hv⟩
  rintro a r _ ⟨v,rfl⟩
  exact hD a r ⟨_,rfl⟩

#print axioms linear_preimages
#print axioms crop_cell
#print axioms star_sum
#print axioms star_prelift
#print axioms bounded_starlift
end OrbitRows.Splice.Geo
