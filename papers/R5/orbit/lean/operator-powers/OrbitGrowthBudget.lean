import OrbitGrowthGeometry

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Growth
open Finset
variable {U Z V W : Type} [Fintype U] [Fintype Z] [Fintype V] [Fintype W]
  [DecidableEq U] [DecidableEq Z] [DecidableEq V] [DecidableEq W]
  {A D : Op U} {B : Op (U ⊕ Z)} {C : Op ((U ⊕ Z) ⊕ V)}
  {Y : Op (((U ⊕ Z) ⊕ V) ⊕ W)} {n : ℕ}

/-- Three independent perturbations still leave one quarter of the budget
for the terminal rectangle. No coefficient depends on their sizes. -/
theorem budget {σ : ℝ} (hs : σ ≤ 1) (h₁ : Transfer A B n)
    (h₂ : PaddedStable B C n σ) (h₃ : PaddedStable C Y n σ)
    (I : Finset ℕ) (a : ℕ → ℂ) (deg : ∀ j ∈ I, 0 < j ∧ j < n)
    {δ M : ℝ} (hδ : 0 < δ) (hm : 0 ≤ M)
    (cost : (∑ j ∈ I, ‖a j‖) ≤ M*(δ/16/2))
    (old : Good ((∑ j ∈ I, a j • A^j)-D) (M*(δ/16/2))) :
    Good ((∑ j ∈ I, a j • Y^j)-paired (paired (paired D 0) 0) 0) (M*δ/4) := by
  have r : 0 ≤ M*δ := mul_nonneg hm hδ.le
  apply linked_poly h₃ hs (by positivity) I a deg (by linarith only [cost,r])
  apply linked_poly h₂ hs (by positivity) I a deg (by linarith only [cost,r])
  apply h₁ I a deg D _ (by positivity) (by linarith only [cost,r])
  rwa [show M*δ/4/2/2/2 = M*(δ/16/2) by ring]

theorem low {r K : ℝ} (hr : 0 < r) (hk : 0 ≤ K)
    (hd : Good D K) (ha : Good (A-D) (r/4)) (hn : 1 < n)
    (h₁ : PaddedStable A B n (r/4)) (h₂ : PaddedStable B C n (r/4))
    (h₃ : PaddedStable C Y n (r/4)) :
    Good (paired (paired (paired D (0 : Op Z)) (0 : Op V)) (0 : Op W)) K ∧
    Good (Y - paired (paired (paired D 0) 0) 0) r := by
  have hb := h₁.1 1 hn
  have hc := h₂.1 1 hn
  have hy := h₃.1 1 hn
  rw [pow_one,pow_one] at hb hc hy
  have e₁ := step_after (show 0 ≤ r/4 by positivity) ha hb
  have e₂ := hc.plus (pad_bound_left e₁ (by positivity) (0 : Op V))
  rw [sub_add_sub_cancel] at e₂
  have e₃ := hy.plus (pad_bound_left e₂ (by positivity) (0 : Op W))
  rw [sub_add_sub_cancel] at e₃
  have zeroZ : Good (0 : Op Z) 0 := by simp [Good,Bound,columns]
  have zeroV : Good (0 : Op V) 0 := by simp [Good,Bound,columns]
  have zeroW : Good (0 : Op W) 0 := by simp [Good,Bound,columns]
  exact ⟨by simpa only [max_eq_left hk] using
    paired_good (paired_good (paired_good hd zeroZ) zeroV) zeroW,
    Bound.mono e₃ (by linarith)⟩

#print axioms budget
#print axioms low
end OrbitRows.Splice.Geo.Growth
