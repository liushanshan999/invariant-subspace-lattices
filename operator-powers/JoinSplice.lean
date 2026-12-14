import JoinOldBound
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Nilpotent.Defs

set_option autoImplicit false
noncomputable section
namespace JoinSplice
open Module Submodule

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {k d : ℕ}

/-- One more direction remains outside the image and the chosen chain head. -/
theorem spare (T : E →L[ℂ] E) (b : E) (ht : T^k = 0) (hk : k < finrank ℂ E) :
    ∃ f : E →L[ℂ] ℂ, (∃ x, f x ≠ 0) ∧ (∀ x, f (T x) = 0) ∧ f b = 0 := by
  let M := LinearMap.range T.toLinearMap ⊔ ℂ ∙ b
  have proper : M < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro full
    let v : Fin k → E := fun j => (T^j.val) b
    let P := span ℂ (Set.range v)
    have all (j : ℕ) (hj : j ≤ k) : ∀ x, (T^j) x ∈ P := by
      induction hj using Nat.decreasingInduction with
      | self => intro x; rw [ht, ContinuousLinearMap.zero_apply]; exact P.zero_mem
      | of_succ j hj ih =>
        intro x
        have hx : x ∈ M := by rw [full]; exact mem_top
        obtain ⟨_,⟨y,rfl⟩,z,hz,rfl⟩ := mem_sup.mp hx
        obtain ⟨c,rfl⟩ := mem_span_singleton.mp hz
        change (T^j) (T y + c • b) ∈ P
        rw [map_add, map_smul, ← ContinuousLinearMap.mul_apply, ← pow_succ]
        exact P.add_mem (ih y) (P.smul_mem c (subset_span ⟨⟨j,hj⟩,rfl⟩))
    have top : P = ⊤ := top_unique fun x _ => by simpa using all 0 (Nat.zero_le k) x
    have hdim : finrank ℂ P ≤ Fintype.card (Fin k) := finrank_range_le_card v
    rw [top,finrank_top,Fintype.card_fin] at hdim
    exact hk.not_ge hdim
  obtain ⟨f,hf,hM⟩ := M.exists_dual_map_eq_bot_of_lt_top proper inferInstance
  have kill (x : E) (hx : x ∈ M) : f x = 0 := by
    rw [← mem_bot ℂ, ← hM]
    exact ⟨x,hx,rfl⟩
  refine ⟨f.toContinuousLinearMap,?_,fun x => kill _ (mem_sup_left ⟨x,rfl⟩),
    kill _ (mem_sup_right (mem_span_singleton_self _))⟩
  by_contra! h
  exact hf (LinearMap.ext h)

/-- Raise the exact nilpotency index by one with an arbitrarily small rank-one link. -/
theorem lengthen (T : E →L[ℂ] E) (b : E) (ht : T^(k+1) = 0)
    (hb : (T^k) b ≠ 0) (hk : k+1 < finrank ℂ E) {ε : ℝ} (he : 0 < ε) :
    ∃ S : E →L[ℂ] E, ‖S - T‖ < ε ∧ S^(k+1+1) = 0 ∧ ∃ x, (S^(k+1)) x ≠ 0 := by
  obtain ⟨f,⟨x,hx⟩,hf,hfb⟩ := spare T b ht hk
  let D := f.smulRight b
  obtain ⟨t,ht0,htε⟩ := exists_pos_mul_lt he ‖D‖
  let S := T + (t:ℂ) • D
  have step (y : E) : S y = T y + (t:ℂ) • (f y • b) := rfl
  have kill (y : E) : f (S y) = 0 := by
    rw [step, map_add, hf, map_smul, map_smul, hfb, smul_zero, smul_zero, add_zero]
  have iter (m : ℕ) (y : E) : (S^(m+1)) y = (T^m) (S y) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hz : f ((S^(m+1)) y) = 0 := by
        rw [pow_succ', ContinuousLinearMap.mul_apply, kill]
      rw [pow_succ' S (m+1), ContinuousLinearMap.mul_apply, step, hz, zero_smul,
        smul_zero, add_zero, ih, pow_succ' T, ContinuousLinearMap.mul_apply]
  refine ⟨S,?_,?_,x,?_⟩
  · unfold S
    rwa [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht0,mul_comm]
  · exact ContinuousLinearMap.ext fun y => by
      rw [iter, ht, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply]
  · rw [iter, step, map_add, ← ContinuousLinearMap.mul_apply, ← pow_succ,
      ht, ContinuousLinearMap.zero_apply, zero_add, map_smul, map_smul]
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne') (smul_ne_zero hx hb)

private theorem finish (dim : finrank ℂ E = d) (hk : k ≤ d) :
    ∀ (T : E →L[ℂ] E) (b : E), T^k = 0 → (T^(k-1)) b ≠ 0 →
    ∀ ε : ℝ, 0 < ε → ∃ S : E →L[ℂ] E, ‖S - T‖ < ε ∧ S^d = 0 ∧ ∃ x, (S^(d-1)) x ≠ 0 := by
  induction hk using Nat.decreasingInduction with
  | self =>
    intro T b ht hb ε he
    exact ⟨T,by simpa using he,ht,b,hb⟩
  | of_succ j hj ih =>
    intro T b ht hb ε he
    cases j with
    | zero =>
      exact (hb (by rw [Nat.zero_sub,ht,ContinuousLinearMap.zero_apply])).elim
    | succ j =>
      have hp := half_pos he
      obtain ⟨U,hu,hn,x,hx⟩ := lengthen T b ht hb (dim.symm ▸ hj) hp
      obtain ⟨S,hs,hn',hy⟩ := ih U x hn hx _ hp
      refine ⟨S,?_,hn',hy⟩
      exact (norm_sub_le_norm_sub_add_norm_sub S U T).trans_lt
        ((add_lt_add hs hu).trans_eq (add_halves ε))

/-- A nilpotent on any positive-dimensional normed space of dimension d can be
    perturbed to a single chain of length d, with no condition number hypothesis. -/
theorem splice (T : E →L[ℂ] E) (dim : finrank ℂ E = d) (hd : 0 < d)
    (hn : IsNilpotent T) {ε : ℝ} (he : 0 < ε) :
    ∃ S : E →L[ℂ] E, ‖S - T‖ < ε ∧ S^d = 0 ∧ ∃ b, (S^(d-1)) b ≠ 0 := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos (dim.symm ▸ hd : 0 < finrank ℂ E)
  have ht := pow_nilpotencyClass hn
  obtain ⟨b,hb⟩ : ∃ x, (T^(nilpotencyClass T-1)) x ≠ 0 := by
    by_contra! h
    exact pow_pred_nilpotencyClass hn (ContinuousLinearMap.ext h)
  have hk := (JoinOldBound.orbit_independent T b ht hb (Finset.range (nilpotencyClass T))
    (fun _ h => Finset.mem_range.mp h)).fintype_card_le_finrank
  rw [Fintype.card_coe,Finset.card_range,dim] at hk
  exact finish dim hk T b ht hb ε he

#print axioms spare
#print axioms lengthen
#print axioms splice
#check @splice
end JoinSplice
