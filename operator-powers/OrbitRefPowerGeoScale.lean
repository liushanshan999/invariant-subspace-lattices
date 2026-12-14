import OrbitGeoScale

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Finset
variable {J X : Type} {d H l : ℕ} (b : Basis (J × Fin d) ℂ (X → ℂ))
  (len : H+l = d) (s t : ℂ)

theorem into_from (hs : s ≠ 0) (ht : t ≠ 0) (a : J) (x : X → ℂ)
    (hx : x ∈ tail b a H) :
    intoTail b len s t a (tailRead b len s t a x) = x := by
  rw [← onto_tail b len s t hs ht a] at hx
  obtain ⟨y,rfl⟩ := hx
  rw [left_inverse b len s t hs ht]

theorem into_scale (a : J) :
    intoTail b len s t a = s • intoTail b len 1 t a := by
  apply (Pi.basisFun ℂ (Fin l)).ext
  intro i
  rw [LinearMap.smul_apply,intoTail,intoTail,Basis.constr_basis,Basis.constr_basis,
    piece,piece,one_mul,mul_smul]

variable {U V I : Type} [Fintype U] [Fintype V] [Fintype I] [DecidableEq U]

theorem suffix_scale (a : I → J) (E : I → (U → ℂ) →ₗ[ℂ] (Fin l → ℂ))
    (D : I → (X → ℂ) →ₗ[ℂ] (V → ℂ)) {ε : ℝ} (he : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ w < ε ∧ ∀ i,
      Bound (fun u => D i (intoTail b len w t (a i) (E i (unitCol u)))) ε := by
  obtain ⟨w,hw,lt,scale⟩ := common_scale (fun i =>
    (D i).comp ((intoTail b len 1 t (a i)).comp (E i))) he
  refine ⟨w,hw,lt,?_⟩
  intro i
  simp only [into_scale b len (w:ℂ) t,LinearMap.smul_apply,map_smul]
  exact scale i

/-- First fix the shift weight and the correction budget. After the
similarity has been scaled, an independent scale on the residual pays
for its inverse on any finite list of desired source maps. -/
theorem two_scales (a : I → J) (E : I → (U → ℂ) →ₗ[ℂ] (Fin l → ℂ))
    (D : I → (X → ℂ) →ₗ[ℂ] (V → ℂ)) {ε : ℝ} (he : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ w < ε ∧
    (∀ i, Bound (fun u => D i (intoTail b len w t (a i) (E i (unitCol u)))) ε) ∧
    ∀ (R K : Type) [Fintype R] [Fintype K] [DecidableEq K] (f : R → J)
      (P : R → (K → ℂ) →ₗ[ℂ] (X → ℂ)) (δ : ℝ), 0 < δ →
      ∃ η : ℝ, 0 < η ∧ η < δ ∧ ∀ r,
        Bound (fun k => (η:ℂ) • tailRead b len w t (f r) (P r (unitCol k))) δ := by
  obtain ⟨w,hw,lt,h⟩ := suffix_scale b len t a E D he
  refine ⟨w,hw,lt,h,?_⟩
  intro R K _ _ _ f P δ hd
  exact common_scale (fun r => (tailRead b len w t (f r)).comp (P r)) hd

#print axioms into_from
#print axioms into_scale
#print axioms suffix_scale
#print axioms two_scales
end OrbitRows.Splice.Geo
