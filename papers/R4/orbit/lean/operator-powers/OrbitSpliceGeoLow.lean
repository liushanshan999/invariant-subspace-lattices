import OrbitSpliceGeoMade

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Finset
variable {U Z V : Type} [Fintype U] [Fintype Z] [Fintype V]
    [DecidableEq U] [DecidableEq Z] [DecidableEq V]

theorem pad_bound_left {A B : Op U} {r : ℝ} (h : Good (A-B) r) (hr : 0 ≤ r) (L : Op Z) :
    Good (paired A L - paired B L) r := by
  rw [paired_sub,sub_self]
  have zero : Good (0 : Op Z) 0 := by simp [Good,Bound,columns]
  simpa only [max_eq_left hr] using paired_good h zero

theorem step_after {A B : Op U} {r : ℝ} (hr : 0 ≤ r)
    {C : Op (U ⊕ Z)} (h : Good (A-B) r) (p : Good (C - paired A 0) r) :
    Good (C - paired B 0) (r+r) := by
  have w := p.plus (pad_bound_left h hr (0 : Op Z))
  rwa [sub_add_sub_cancel] at w

/-- The actual power controls after both nonzero connections, including
the first and second zero banks, use a tolerance fixed before their sizes. -/
theorem low_combined {B W : Op U} {A : Op (U ⊕ Z)} {C : Op ((U ⊕ Z) ⊕ V)}
    {r K : ℝ} (hr : 0 < r) (hk : 0 ≤ K)
    (hb : Good B K) (hw : Good (W-B) (r/4))
    {n : ℕ} (hn : 1 < n) (ha : PaddedStable W A n (r/4))
    (hc : PaddedStable A C n (r/4)) :
    Good (paired (paired B (0 : Op Z)) (0 : Op V)) K ∧
    Good (C - paired (paired B 0) 0) r := by
  have h₁ := ha.1 1 hn
  have h₂ := hc.1 1 hn
  rw [pow_one,pow_one] at h₁ h₂
  have h₃ := step_after (show 0 ≤ r/4 by positivity) hw h₁
  have h₄ := h₂.plus (pad_bound_left h₃ (by positivity) (0 : Op V))
  rw [sub_add_sub_cancel] at h₄
  have zeroZ : Good (0 : Op Z) 0 := by simp [Good,Bound,columns]
  have zeroV : Good (0 : Op V) 0 := by simp [Good,Bound,columns]
  exact ⟨by simpa only [max_eq_left hk] using paired_good (paired_good hb zeroZ) zeroV,
    Bound.mono h₄ (by linarith)⟩

#print axioms pad_bound_left
#print axioms step_after
#print axioms low_combined
end OrbitRows.Splice.Geo
