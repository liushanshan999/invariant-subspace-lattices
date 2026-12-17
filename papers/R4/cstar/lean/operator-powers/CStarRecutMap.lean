import CStarContinuous

set_option autoImplicit false
noncomputable section
namespace CStarRamp
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] [Nontrivial A] [Nontrivial B]
  [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

omit [Nontrivial A] [Nontrivial B] in
theorem weight_map (π : A →⋆ₐ[ℂ] B) {a y : A} {s : ℝ}
    (hy : 1 ≤ y) (hw : star a * y * a ≤ (s^2) • y) :
    1 ≤ π y ∧ star (π a) * π y * π a ≤ (s^2) • π y := by
  have h : π ((s^2) • y) = (s^2) • π y := π.toAlgHom.map_smul_of_tower _ y
  exact ⟨by simpa only [map_one] using OrderHomClass.mono π hy,
    by simpa only [map_mul, map_star,h] using OrderHomClass.mono π hw⟩

omit [Nontrivial A] in
/-- Both grids can be extended to the larger length, even when the
norm drops in the quotient. -/
theorem rampMap_map (π : A →⋆ₐ[ℂ] B) (a y : A) (hy : 1 ≤ y) :
    π (rampMap a y) = rampMap (π a) (π y) := by
  have sa := IsSelfAdjoint.of_nonneg (zero_le_one.trans hy)
  have sb := IsSelfAdjoint.of_nonneg (map_nonneg π (zero_le_one.trans hy))
  have cont : Continuous π := by
    have h : LipschitzWith 1 π := by
      apply LipschitzWith.of_dist_le_mul
      intro x z
      simpa only [NNReal.coe_one,one_mul,dist_eq_norm,map_sub] using
        NonUnitalStarAlgHom.norm_apply_le π (x-z)
    exact h.continuous
  have hn := (NonUnitalStarAlgHom.norm_apply_le π y).trans (Nat.le_ceil ‖y‖)
  rw [rampMap_eq (π a) (π y) _ hn, rampMap, triangular, triangular, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h : ContinuousOn (fun t => cut 1 j t / t) (spectrum ℝ y) :=
    (cut_continuous 1 j).continuousOn.div continuousOn_id fun t ht =>
      (zero_lt_one.trans_le ((CFC.one_le_iff (R := ℝ) y sa).mp hy t ht)).ne'
  rw [map_mul,map_mul,map_sub,map_one,
    π.map_cfc _ _ ((prev_continuous 1 j).div_const 1).continuousOn cont sa sb,
    π.map_cfc _ _ h cont sa sb]

#print axioms weight_map
#print axioms rampMap_map
end CStarRamp
