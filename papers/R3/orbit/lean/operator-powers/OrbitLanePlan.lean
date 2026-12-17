import OrbitLaneRules
import OrbitLaneClip
import OrbitLaneBatch

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module OrbitField Finset
variable {J X E : Type} [Fintype J] [DecidableEq J] [Fintype X]
    [PseudoMetricSpace E] {d m : ℕ}

/-- Fix the geometry tolerance before choosing the new shift or its basis. -/
theorem plan_write (b : Basis (J × Fin d) ℂ (X → ℂ))
    {P : Finset J → Prop} (hp : P ∅) (q : Fin m → Rule J) (hq : CompleteRules P q)
    (a : J) (u v : E → X → ℂ) {L : NNReal} (hu : LipschitzWith L u)
    (hv : BoundedField v) (src : ∀ x, v x ∈ tail b a 0)
    {K : Set E} (hc : IsCompact K) (supp : ∀ x, v x ≠ 0 → x ∈ K)
    (avoid : ∀ x ∈ K, ∀ I, P I → a ∉ I → u x ∉ colours b I 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ A : ℝ, 0 ≤ A ∧ ε/2 + δ*A ≤ ε ∧
      ∃ u' : E → X → ℂ, (∀ x ∈ K, u' x = u x) ∧
      Ready b q (univ.filter fun i => (q i).src = a) u' v A := by
  obtain ⟨y,hy,eq⟩ := clip_input hc u hu
  let s := univ.filter (fun i => (q i).src = a)
  have same (i : Fin m) (hi : i ∈ s) (x : E) : v x ∈ tail b (q i).src 0 := by
    rw [(mem_filter.mp hi).2]
    exact src x
  have good (x : E) (hx : x ∈ K) : ∃ i ∈ s, ∀ j ∈ team (q i), proj b j (y x) ≠ 0 := by
    obtain ⟨r,hr,h⟩ := detect_rule b hp q hq a (u x) (avoid x hx)
    rw [eq x hx]
    exact ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,h⟩
  obtain ⟨A,ha,h⟩ := prepare b q s y v hy hv same hc supp good
  refine ⟨ε/2/(1+A),by positivity,A,ha,?_,y,eq,h⟩
  have small : ε/2/(1+A)*A ≤ ε/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  linarith

#print axioms plan_write
#check @plan_write
end OrbitRows.Splice.Geo
