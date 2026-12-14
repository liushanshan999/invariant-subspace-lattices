import OrbitSpliceGeoLow

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Finset
variable {U Z V : Type} [Fintype U] [Fintype Z] [Fintype V]
    [DecidableEq U] [DecidableEq Z] [DecidableEq V]

/-- Budget for one interpolant and its coefficients together. -/
theorem twice_budget {W : Op U} {C : Op ((U ⊕ Z) ⊕ V)} {n : ℕ}
    (h : Twice W C n) (I : Finset ℕ) (a : ℕ → ℂ) (deg : ∀ i ∈ I, 0 < i ∧ i < n)
    (D : Op U) {δ M : ℝ} (hδ : 0 < δ) (hm : 0 ≤ M)
    (cost : (∑ i ∈ I, ‖a i‖) ≤ M * (δ/4/2))
    (old : Good ((∑ i ∈ I, a i • W^i) - D) (M * (δ/4/2))) :
    Good ((∑ i ∈ I, a i • C^i) - paired (paired D 0) 0) (M*δ - ∑ i ∈ I, ‖a i‖) := by
  have h₀ : 0 ≤ M*δ := mul_nonneg hm hδ.le
  have val : M * (δ/4/2) = (M*δ/2)/4 := by ring
  have ok := h I a deg D (M*δ/2) (by positivity) (cost.trans_eq val) (val ▸ old)
  exact Bound.mono ok (by linarith only [cost,h₀])

theorem stability_with_banks {K ζ : ℝ} (hk : 0 ≤ K) (hζ : 0 < ζ) (d : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r/4 ≤ 1 ∧ ∀ (U Z V : Type)
      [Fintype U] [Fintype Z] [Fintype V] [DecidableEq U] [DecidableEq Z] [DecidableEq V]
      {B W : Op U} {A : Op (U ⊕ Z)} {C : Op ((U ⊕ Z) ⊕ V)} {n : ℕ},
      Good B K → Good (W-B) (r/4) → 1 < n → PaddedStable W A n (r/4) →
      PaddedStable A C n (r/4) → Stable C (paired (paired B 0) 0) d ζ := by
  obtain ⟨r,hr,lt,estimate⟩ := low_polynomials d hk (lt_min hζ (by norm_num : (0:ℝ) < 1))
  refine ⟨r,hr,by linarith [(lt_min_iff.mp lt).2],?_⟩
  intro U Z V _ _ _ _ _ _ B W A C n hb hw hn ha hc
  obtain ⟨ref,h⟩ := low_combined hr hk hb hw hn ha hc
  apply stable_of_range
  intro a
  exact Bound.mono (estimate _ _ _ ref h a)
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sum_nonneg fun _ _ => norm_nonneg _))

#print axioms twice_budget
#print axioms stability_with_banks
end OrbitRows.Splice.Geo
