import CStarCompress
import CStarReach

set_option autoImplicit false
noncomputable section
namespace Recut
open Filter Set Topology
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] [Nontrivial A]

theorem walk (π : A →⋆ₐ[ℂ] B) (surj : Function.Surjective π)
    (p : ℝ → B) (hp : ContinuousOn p (Icc 0 1))
    (P : A → Prop) (R : ℝ) (bd : ∀ x, P x → ‖x‖ + 1 ≤ R)
    (start : ∃ a, π a = p 0 ∧ P a) (good : Works π p R P) :
    ∃ y : A, π y = p 1 ∧ P y := by
  obtain ⟨K,hk,lift⟩ := open_bound π surj
  obtain ⟨η,he,works⟩ := good
  let r := min η 1 / (4*K)
  have hr : 0 < r := div_pos (lt_min he zero_lt_one) (by positivity)
  apply reach p hp (fun b => ∃ x, π x = b ∧ P x) start hr
  rintro t ht ⟨x,hx,px⟩ b hb
  obtain ⟨d,hd,nd⟩ := lift (b-p t)
  rw [dist_eq_norm] at hb
  have sm : 4 * ‖d‖ < min η 1 := by
    have l := (lt_div_iff₀ (by positivity : 0 < 4*K)).mp hb
    linarith only [l,nd]
  obtain ⟨l,hl,hy,hs,ev⟩ := compress π x d
  have nx := bd x px
  have e := works t ht x hx (by linarith only [nx]) px l hy hs (ev.mono (by
    intro y h
    have m := lt_min_iff.mp (h.2.trans_lt sm)
    refine ⟨?_,m.1⟩
    have d' := norm_sub_norm_le y x
    rw [← dist_eq_norm] at d'
    linarith only [d',m.2,nx]))
  obtain ⟨y,eq,py⟩ := (ev.and e).exists
  exact ⟨y,by rw [eq.1,hx,hd,add_sub_cancel],py⟩

variable [Nontrivial B]

theorem ordinary (π : A →⋆ₐ[ℂ] B) (surj : Function.Surjective π) (b : B) :
    FiniteLift π b := by
  intro u δ close ε he F valid
  let r := 2*δ+ε
  let R := ‖u.x‖+r+1
  have h0 := close 0 (left_mem_Icc.mpr zero_le_one)
  have pos : 0 < r := by unfold r; linarith only [h0,he,dist_nonneg (x := u.q 0) (y := b)]
  have distok (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖u.q t ^ 1 - π u.x‖ < r := by
    rw [pow_one,← u.start,← dist_eq_norm]
    exact (dist_triangle_right _ _ b).trans_lt (by unfold r; linarith only [close t ht,h0,he])
  have h := test_works π surj u.q u.cq R u.x 1 r distok
  simp only [pow_one, ← dist_eq_norm] at h
  have all := h.and (works_list π surj u.q u.cq R F (fun v hv => (valid v hv).2.2))
  have init : dist u.x u.x < r := by rwa [dist_self]
  obtain ⟨y,hy,dy,py⟩ := walk π surj u.q u.cq _ R (by
    intro x hx
    have le := norm_sub_norm_le x u.x
    rw [← dist_eq_norm] at le
    unfold R
    linarith only [hx.1,le]) ⟨u.x,u.start.symm,init, fun v hv => (valid v hv).2.1⟩ all
  exact ⟨y,hy.trans u.finish,dy.le,py⟩

#print axioms walk
#print axioms ordinary
#check @ordinary
end Recut
