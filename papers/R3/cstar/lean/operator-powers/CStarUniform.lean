import CStarTestStrict

set_option autoImplicit false
noncomputable section
namespace Recut
open Filter Set Topology
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] [Nontrivial A] [Nontrivial B]

def Works (π : A →⋆ₐ[ℂ] B) (p : ℝ → B) (R : ℝ) (P : A → Prop) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ (t : ℝ), t ∈ Icc (0:ℝ) 1 → ∀ x : A, π x = p t → ‖x‖ ≤ R →
    P x → ∀ l : Filter A, StrictLeft π l id x → StrictLeft π l star (star x) →
    (∀ᶠ y in l, ‖y‖ ≤ R ∧ dist y x < η) → ∀ᶠ y in l, P y

omit [Nontrivial A] [Nontrivial B] in
theorem Works.and {π : A →⋆ₐ[ℂ] B} {p : ℝ → B} {R : ℝ} {P Q : A → Prop}
    (h : Works π p R P) (g : Works π p R Q) : Works π p R (fun x => P x ∧ Q x) := by
  obtain ⟨r,hr,a⟩ := h
  obtain ⟨s,hs,b⟩ := g
  refine ⟨min r s,lt_min hr hs,fun t ht x hx nx pq l d e close => ?_⟩
  exact (a t ht x hx nx pq.1 l d e (close.mono fun _ h => ⟨h.1,(lt_min_iff.mp h.2).1⟩)).and
    (b t ht x hx nx pq.2 l d e (close.mono fun _ h => ⟨h.1,(lt_min_iff.mp h.2).2⟩))

/-- The tolerance depends on the compact quotient path and on R, not
on the margin between the current lift and the boundary. -/
theorem test_works (π : A →⋆ₐ[ℂ] B) (surj : Function.Surjective π)
    (p : ℝ → B) (hp : ContinuousOn p (Icc 0 1)) (R : ℝ)
    (c : A) (k : ℕ) (r : ℝ) (ok : ∀ t ∈ Icc (0:ℝ) 1, ‖p t ^ k - π c‖ < r) :
    Works π p R (fun x => ‖x ^ k - c‖ < r) := by
  have hr := (norm_nonneg _).trans_lt (ok 0 (left_mem_Icc.mpr zero_le_one))
  have hc : ContinuousOn (fun t => ‖square (test (p t) (π c) k r)‖) (Icc 0 1) := by
    have ht : ContinuousOn (fun t => test (p t) (π c) k r) (Icc 0 1) :=
      continuousOn_const.smul ((hp.pow k).sub continuousOn_const)
    exact (ht.star.mul ht).norm
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  obtain ⟨D,lo,hi⟩ := exists_between ((test_lt (p a) (π c) k hr).mpr (ok a ha))
  obtain ⟨K,hk,lift⟩ := open_bound π surj
  obtain ⟨η,he,hη⟩ := test_tolerance R r K D k hk hi
  refine ⟨η,he,?_⟩
  intro t ht x hx nx valid l h1 h2 close
  have hd : ‖π (square (test x c k r))‖ < D := by
    rw [map_test,hx]
    exact (hm ht).trans_lt lo
  have g := strict_test π h1 h2 (close.mono fun _ h => h.1) c k r
  have s := stable π hk lift _ _ ((test_lt x c k hr).mpr valid) hd hi
    (fun _ => by simp only [IsSelfAdjoint,square,star_mul,star_star]) g
  have res := s (close.mono fun y h =>
    (test_gap c k hr nx h.1 valid).trans_lt (hη _ dist_nonneg h.2))
  exact res.mono fun y h => (test_lt y c k hr).mp h

#print axioms Works.and
#print axioms test_works
end Recut
