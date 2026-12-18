import JoinOldBound

set_option autoImplicit false
noncomputable section
namespace JoinSmallCopy
open Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {d : ℕ}

abbrev Model (d : ℕ) := EuclideanSpace ℂ (Fin d)

private def std (d : ℕ) : Basis (Fin d) ℂ (Model d) := PiLp.basisFun 2 ℂ (Fin d)

private def next (i : Fin d) : Model d :=
  if hi : i.val + 1 < d then std d ⟨i.val+1,hi⟩ else 0

def shift (d : ℕ) : Model d →L[ℂ] Model d :=
  LinearMap.toContinuousLinearMap ((std d).constr ℂ next)

private theorem on_std (i : Fin d) : shift d (std d i) = next i :=
  (std d).constr_basis ℂ next i

/-- Put any nonzero weight on the model shift by rescaling the chain basis. -/
theorem weighted (W : E →L[ℂ] E) (b : E) (dim : finrank ℂ E = d)
    (nil : W^d = 0) (long : (W^(d-1)) b ≠ 0) {s : ℂ} (hs : s ≠ 0) :
    ∃ X : Model d ≃L[ℂ] E, ∀ x, W (X x) = X ((s • shift d) x) := by
  let h := JoinOldBound.orbit_independent W b nil long (Finset.range d)
    (fun _ h => Finset.mem_range.mp h)
  let f : Fin d → ↥(Finset.range d) := fun i => ⟨i.val,Finset.mem_range.mpr i.isLt⟩
  have inj : Function.Injective f := fun _ _ he => Fin.ext (congrArg Subtype.val he)
  let v : Fin d → E := fun i => (s⁻¹)^i.val • (W^i.val) b
  have ind : LinearIndependent ℂ v :=
    (h.comp f inj).units_smul (fun i => Units.mk0 ((s⁻¹)^i.val) (pow_ne_zero _ (inv_ne_zero hs)))
  let a : Basis (Fin d) ℂ E :=
    Basis.mk ind (ind.span_eq_top_of_card_eq_finrank' (by simp [dim])).ge
  let X := ((std d).equiv a (Equiv.refl _)).toContinuousLinearEquiv
  have at_i (i : Fin d) : X (std d i) = (s⁻¹)^i.val • (W^i.val) b := by
    change (std d).equiv a (Equiv.refl _) (std d i) = v i
    rw [Basis.equiv_apply, show (Equiv.refl (Fin d)) i = i from rfl]
    exact congrFun (Basis.coe_mk ind _) i
  refine ⟨X, ?_⟩
  suffices he : W.toLinearMap.comp X.toLinearEquiv.toLinearMap =
      X.toLinearEquiv.toLinearMap.comp (s • shift d).toLinearMap from
    fun x => LinearMap.congr_fun he x
  apply (std d).ext
  intro i
  change W (X (std d i)) = X ((s • shift d) (std d i))
  rw [at_i, map_smul, ← ContinuousLinearMap.mul_apply, ← pow_succ',
    ContinuousLinearMap.smul_apply, on_std, next]
  split
  · rw [map_smul, at_i]
    dsimp only
    rw [pow_succ' s⁻¹, mul_smul, smul_inv_smul₀ hs]
  · next hi =>
      rw [pow_eq_zero_of_le (le_of_not_gt hi) nil, ContinuousLinearMap.zero_apply,
        smul_zero, smul_zero, map_zero]

/-- Shrink the model operator, then the similarity, and only then the inverse error. -/
theorem small_copy (W : E →L[ℂ] E) (b : E) (dim : finrank ℂ E = d)
    (nil : W^d = 0) (long : (W^(d-1)) b ≠ 0) {α β γ : ℝ}
    (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ) :
    ∃ X : Model d ≃L[ℂ] E, ∃ Z : Model d →L[ℂ] Model d, ∃ η : ℝ,
      0 < η ∧ (∀ x, W (X x) = X (Z x)) ∧ ‖Z‖ < α ∧
      ‖X.toContinuousLinearMap‖ < β ∧ η * ‖X.symm.toContinuousLinearMap‖ < γ := by
  obtain ⟨s,hs,hsa⟩ := exists_pos_mul_lt ha ‖shift d‖
  obtain ⟨A,hA⟩ := weighted W b dim nil long (Complex.ofReal_ne_zero.mpr hs.ne')
  obtain ⟨r,hr,hrb⟩ := exists_pos_mul_lt hb ‖A.toContinuousLinearMap‖
  let X := A.trans (LinearEquiv.smulOfNeZero ℂ E (r:ℂ)
    (Complex.ofReal_ne_zero.mpr hr.ne')).toContinuousLinearEquiv
  obtain ⟨η,hη,hηc⟩ := exists_pos_mul_lt hc ‖X.symm.toContinuousLinearMap‖
  refine ⟨X,(s:ℂ) • shift d,η,hη,?_,?_,?_,by rwa [mul_comm]⟩
  · intro x
    change W ((r:ℂ) • A x) = (r:ℂ) • A (((s:ℂ) • shift d) x)
    rw [map_smul, hA]
  · rwa [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, mul_comm]
  · have he : X.toContinuousLinearMap = (r:ℂ) • A.toContinuousLinearMap :=
      ContinuousLinearMap.ext fun _ => rfl
    rwa [he, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_comm]

#print axioms weighted
#print axioms small_copy
end JoinSmallCopy
