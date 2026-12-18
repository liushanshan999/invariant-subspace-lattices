import OrbitEnergySupWrite

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy
open Finset Filter Topology OrbitLimit
variable {P E : Type} [SemilatticeSup P] [OrderBot P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {c : Cuts P E} {N : ℕ}

/-- First part of A(17), tested only on the physical ball. -/
def onBall (c : Cuts P E) (N : ℕ) (J u : ℕ → E →ₗ[ℂ] E) (f : ℕ → E → E)
    (y : E) (e : ℕ → ℝ) (q : ℕ → E → ℂ) : Prop :=
  ∀ j, N ≤ j → ∀ z, c.p (j+1) z = z → ‖z‖ ≤ (j:ℝ)+2 →
    ‖f (j+1) z - output (J j) (f j (u j z)) (f j (c.p j z)) -
      output (J j) 0 (q j z • y)‖ ≤ e j - e (j+1)

theorem onBall.physical {J u : ℕ → E →ₗ[ℂ] E} {f : ℕ → E → E} {y : E}
    {e : ℕ → ℝ} {q : ℕ → E → ℂ} (h : onBall c N J u f y e q)
    (x : E) (hx : ‖x‖ ≤ (N:ℝ)+2) :
    physical N J u c.p f x y e (fun j => q j (c.p (j+1) x)) := by
  intro j hj
  have hz : ‖c.p (j+1) x‖ ≤ (j:ℝ)+2 :=
    ((c.p (j+1)).le_opNorm x).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (c.contract _)).trans (hx.trans (add_le_add_right (Nat.cast_le.mpr hj) _)))
  simpa only [c.nested] using h j hj _ (c.idem (j+1) x) hz

theorem late (c : Cuts P E) (x : E) :
    ∀ᶠ n in atTop, c.b n * ‖x‖ ≤ 2 ∧ ‖x‖ ≤ (n:ℝ)+2 := by
  have hz : Tendsto (fun n => c.b n * ‖x‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using c.vanish.mul_const ‖x‖
  filter_upwards [hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 2)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ‖x‖)] with n h hn
  exact ⟨le_of_lt h,hn.trans (le_add_of_nonneg_right (by norm_num))⟩

/-- The exact quantifier order required by `Heads.Writes.write`, at
the already scaled input. The bound on a lift may depend on the round. -/
def achieved (S : Sections E) (x y : E) : Prop :=
  ∃ (e A D : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧ Tendsto D atTop (𝓝 0) ∧
    ∀ᶠ r in atTop, ∀ᶠ m in atTop, ∃ l : Lift S m (e m) (A r),
      ‖l.U (S.P m x) - y‖ ≤ D r

theorem achieve (S : Sections E) (x y : E) (n : ℕ → ℕ) (err e A T g : ℕ → ℝ)
    (K : ℝ) (hn : Tendsto n atTop atTop) (herr : Tendsto err atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0)) (ht : Tendsto T atTop (𝓝 0))
    (hg : Tendsto g atTop (𝓝 0))
    (work : ∀ᶠ r in atTop, ∀ᶠ m in atTop, ∃ l : Lift S m (e m) (A r),
      ‖l.U (S.P m x) - y‖ ≤ err (n r) + (K * T r + g r + 8 * T r * ‖y‖)) :
    achieved S x y := by
  refine ⟨e,A,fun r => err (n r) + (K * T r + g r + 8 * T r * ‖y‖),he,?_,work⟩
  simpa only [Function.comp_def,mul_zero,zero_mul,add_zero] using
    (herr.comp hn).add (((ht.const_mul K).add hg).add ((ht.const_mul 8).mul_const ‖y‖))

#print axioms onBall.physical
#print axioms late
#print axioms achieve
end OrbitClosed.Energy
