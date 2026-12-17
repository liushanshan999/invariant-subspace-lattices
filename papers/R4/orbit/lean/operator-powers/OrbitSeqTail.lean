import OrbitSeqCompare

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Copies
open OrbitRows OrbitLimit Polynomial Filter Topology
variable {I J : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)] {a : Windows I}
    {g : a.Copies J} {m : ℕ} {e b : ℝ} {U V : Op (I m)} {s : Finset ℕ} {c : ℕ → ℂ}
    (h : g.Fit m e b U V s c)
include h

/-- One and the same polynomial works in every sequence norm. -/
theorem Fit.lift_exists (p : Scale) :
    ∃ l : Lift (a.tower p).sections m e b, l.U = lift p (a.i m) U ∧ l.p = asPoly s c := by
  let H (j : ℕ) : Op (I j) := if hj : m+1 ≤ j then (h.comparison j hj).choose else 0
  refine ⟨⟨asPoly s c,lift p (a.i m) U,fun j => lift p (a.i j) (H j),debt a.w m e,
    cap m e b,h.pos_cost,(a.dec (Nat.zero_le (m+1))).trans a.small,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · simp [debt,cap]
  · intro j hj
    exact ⟨(debt_next _ _ _ _).le,(cap_next _ _ _ _ hj).le⟩
  · intro j hj x
    obtain ⟨_,ht,_⟩ := (h.comparison j hj).choose_spec
    change ‖aeval (lift p (a.i j) (a.T j)) (asPoly s c) x - lift p (a.i j) (H j) x‖ ≤ _
    rw [lift_poly _ _ _ _ _ h.pos,← ContinuousLinearMap.sub_apply,lift_sub]
    simp only [H,dif_pos hj]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (lift_norm _ _ _ (h.debt_nonneg j hj) ht) (norm_nonneg _))
  · intro j hj x
    obtain ⟨_,_,_,_,old,_⟩ := (h.comparison j hj).choose_spec
    change lift p (a.i j) (H j) (cut p (a.i m) x) = lift p (a.i m) U (cut p (a.i m) x)
    simp only [H,dif_pos hj,lift_cut]
    exact old p x
  intro j hj x
  obtain ⟨K,_,_,hk,_,rest⟩ := (h.comparison j hj).choose_spec
  change ‖lift p (a.i j) (H j) (x - cut p (a.i m) x)‖ ≤ _
  simp only [H,dif_pos hj,rest p x]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (lift_norm p _ K (h.cap_nonneg j) hk) (norm_nonneg _))

/-- The comparison at the strong limit, with no physical head norm
in the coefficient multiplying the truncation error. -/
theorem Fit.limit_bound (p : Scale) (T : Space p →L[ℂ] Space p)
    (ht : ∀ x, Tendsto (fun j => lift p (a.i j) (a.T j) x) atTop (𝓝 (T x))) (x : Space p) :
    ‖aeval T (asPoly s c) x - lift p (a.i m) U x‖ ≤
      2*e*‖x‖ + max b (2*e)*‖x - cut p (a.i m) x‖ := by
  obtain ⟨l,hu,hp⟩ := h.lift_exists p
  have t := (a.tower p).sections.block_bound T ht l.p m l.U l.H l.D l.B e b
    l.pos l.small l.start l.next l.err l.old l.rest x
  rw [hp,hu] at t
  change ‖aeval T (asPoly s c) x - lift p (a.i m) U (cut p (a.i m) x)‖ ≤ _ at t
  rw [lift_cut] at t
  exact t

#print axioms Fit.lift_exists
#print axioms Fit.limit_bound
end OrbitSeq.Windows.Copies
