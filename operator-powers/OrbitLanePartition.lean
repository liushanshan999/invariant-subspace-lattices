import OrbitLaneGate
import OrbitLaneCover

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Finset OrbitField
variable {E I J X : Type} [PseudoMetricSpace E]

theorem split_weights (s : Finset I) (f : I → E → ℝ) (hf : ∀ i, Regular (f i)) :
    ∃ w : I → E → ℝ, (∀ i, Regular (w i)) ∧
      (∀ i, ∀ x, f i x = 0 → w i x = 0) ∧
      ∀ x, (∃ i ∈ s, f i x = 1) → ∑ i ∈ s, w i x = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨f,hf,fun _ _ h => h,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨v,hv,off,total⟩ := ih
    let w (i : I) (x : E) := if i = a then f a x else (1-f a x)*v i x
    refine ⟨w,?_,?_,?_⟩
    · intro i
      by_cases h : i = a
      · simpa only [w,if_pos h] using hf a
      simpa only [w,if_neg h] using
        ((OrbitField.const (E := E) (1:ℝ)).sub (hf a)).mul (hv i)
    · intro i x h
      by_cases hi : i = a
      · subst i
        simp [w,h]
      simp [w,hi,off i x h]
    intro x h
    have rest : (∑ i ∈ s, w i x) = (1-f a x) * ∑ i ∈ s, v i x := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi => if_neg (show i ≠ a from fun e => ha (e ▸ hi))
    rw [sum_insert ha,rest,show w a x = f a x from if_pos rfl]
    obtain ⟨i,hi,hi'⟩ := h
    rcases mem_insert.mp hi with rfl|h
    · simp [hi']
    rw [total x ⟨i,h,hi'⟩]
    ring

#print axioms split_weights
end OrbitRows.Splice.Geo
