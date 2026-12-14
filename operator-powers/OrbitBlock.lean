import OrbitLimit

set_option autoImplicit false
noncomputable section
namespace OrbitLimit.Sections
open Filter Topology Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (s : Sections E) (T : E →L[ℂ] E)
    (ht : ∀ x, Tendsto (fun j => s.S j x) atTop (𝓝 (T x)))
include ht

theorem polynomial_limit (p : ℂ[X]) (x : E) :
    Tendsto (fun j => aeval (s.S j) p x) atTop (𝓝 (aeval T p x)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C, ContinuousLinearMap.algebraMap_apply]
    exact tendsto_const_nhds
  | add p q hp hq =>
    simp only [map_add, ContinuousLinearMap.add_apply]
    exact hp.add hq
  | monomial n a _ =>
    simp only [map_mul, map_pow, aeval_C, aeval_X, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.algebraMap_apply]
    exact (s.fixed_power T ht (n+1) x).const_smul a

/-- Pass the finite block comparison to the limit. `D` measures the
comparison error and `B` measures only the tail. `U` need not be bounded
uniformly in the level. Both input estimates are one-step recurrences. -/
theorem block_bound (p : ℂ[X]) (m : ℕ) (U : E →L[ℂ] E)
    (H : ℕ → E →L[ℂ] E) (D B : ℕ → ℝ) (e b : ℝ)
    (he : 0 ≤ e) (hw : s.w (m+1) ≤ 1)
    (base : D (m+1) ≤ e ∧ B (m+1) ≤ b)
    (step : ∀ j, m+1 ≤ j →
      D (j+1) ≤ D j + (s.w j - s.w (j+1)) * e ∧ B (j+1) ≤ max (B j) (2*e))
    (compare : ∀ j, m+1 ≤ j → ∀ x, ‖aeval (s.S j) p x - H j x‖ ≤ D j * ‖x‖)
    (head : ∀ j, m+1 ≤ j → ∀ x, H j (s.P m x) = U (s.P m x))
    (tail : ∀ j, m+1 ≤ j → ∀ x, ‖H j (x - s.P m x)‖ ≤ B j * ‖x - s.P m x‖)
    (x : E) :
    ‖aeval T p x - U (s.P m x)‖ ≤ 2*e*‖x‖ + max b (2*e)*‖x - s.P m x‖ := by
  have bound (j : ℕ) (hj : m+1 ≤ j) :
      D j + s.w j * e ≤ 2*e ∧ B j ≤ max b (2*e) := by
    induction j, hj using Nat.le_induction with
    | base =>
      refine ⟨?_, base.2.trans (le_max_left _ _)⟩
      linarith only [base.1, mul_le_mul_of_nonneg_right hw he]
    | succ j hj ih =>
      obtain ⟨hd,hb⟩ := step j hj
      refine ⟨?_, hb.trans (max_le ih.2 (le_max_right _ _))⟩
      linarith only [hd, ih.1]
  apply le_of_tendsto (((s.polynomial_limit T ht p x).sub
    (tendsto_const_nhds (x := U (s.P m x)))).norm)
  filter_upwards [eventually_ge_atTop (m+1)] with j hj
  obtain ⟨hd,hb⟩ := bound j hj
  have hd' := (le_add_of_nonneg_right (mul_nonneg (s.pos j) he)).trans hd
  rw [← dist_eq_norm, ← head j hj x]
  refine (dist_triangle _ (H j x) _).trans ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact add_le_add ((compare j hj x).trans (mul_le_mul_of_nonneg_right hd' (norm_nonneg _)))
    ((tail j hj x).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))

#print axioms polynomial_limit
#print axioms block_bound
end OrbitLimit.Sections

namespace OrbitLimit
open Filter Topology Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Comparison data for a single polynomial lift. These are finite-section
estimates, with a separate tail budget for each batch. -/
structure Lift (s : Sections E) (m : ℕ) (e b : ℝ) where
  p : ℂ[X]
  U : E →L[ℂ] E
  H : ℕ → E →L[ℂ] E
  D : ℕ → ℝ
  B : ℕ → ℝ
  pos : 0 ≤ e
  small : s.w (m+1) ≤ 1
  start : D (m+1) ≤ e ∧ B (m+1) ≤ b
  next : ∀ j, m+1 ≤ j →
    D (j+1) ≤ D j + (s.w j - s.w (j+1)) * e ∧ B (j+1) ≤ max (B j) (2*e)
  err : ∀ j, m+1 ≤ j → ∀ x, ‖aeval (s.S j) p x - H j x‖ ≤ D j * ‖x‖
  old : ∀ j, m+1 ≤ j → ∀ x, H j (s.P m x) = U (s.P m x)
  rest : ∀ j, m+1 ≤ j → ∀ x, ‖H j (x - s.P m x)‖ ≤ B j * ‖x - s.P m x‖

/-- For each sufficiently late batch it suffices to have lifts at all
sufficiently late stages. The lifts and their tail budget need not be
uniform across batches. -/
theorem target (s : Sections E) (T : E →L[ℂ] E) (x y : E)
    (ht : ∀ z, Tendsto (fun j => s.S j z) atTop (𝓝 (T z)))
    (e B D : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (hD : Tendsto D atTop (𝓝 0))
    (write : ∀ᶠ r in atTop, ∀ᶠ m in atTop, ∃ l : Lift s m (e m) (B r),
        ‖l.U (s.P m x) - y‖ ≤ D r) :
    y ∈ closure (Set.range fun p : ℂ[X] => aeval T p x) := by
  let f (r m : ℕ) : E := by
    classical
    exact if h : ∃ l : Lift s m (e m) (B r), ‖l.U (s.P m x) - y‖ ≤ D r then
      h.choose.U (s.P m x) else 0
  apply OrbitTail.two_limits _ y x s.P f e B D (s.trunc x) he hD
  · filter_upwards [write] with r hr
    filter_upwards [hr] with m h
    let l := h.choose
    refine ⟨aeval T l.p x, ⟨l.p, rfl⟩, ?_⟩
    simp only [f, dif_pos h]
    exact s.block_bound T ht l.p m l.U l.H l.D l.B (e m) (B r) l.pos l.small
      l.start l.next l.err l.old l.rest x
  · filter_upwards [write] with r hr
    filter_upwards [hr] with m h
    simp only [f, dif_pos h]
    exact h.choose_spec

variable {I : Type} {F : I → Type} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℂ (F i)]

theorem target_in_every_tail [∀ i, CompleteSpace (F i)] (s : ∀ i, Sections (F i))
    (visits : ∀ q : ℕ, 0 < q → Visits s q) :
    ∃ T : ∀ i, F i →L[ℂ] F i, (∀ i, ‖T i‖ ≤ (s i).C) ∧
      (∀ i x, Tendsto (fun j => (s i).S j x) atTop (𝓝 (T i x))) ∧
      ∀ i (x y : F i) (e B D : ℕ → ℝ), Tendsto e atTop (𝓝 0) → Tendsto D atTop (𝓝 0) →
      (∀ᶠ r in atTop, ∀ᶠ m in atTop, ∃ l : Lift (s i) m (e m) (B r),
        ‖l.U ((s i).P m x) - y‖ ≤ D r) →
      ∀ q : ℕ, 0 < q → ∀ N : ℕ, y ∈ closure {z | ∃ n : ℕ, N ≤ n ∧ ((T i ^ q) ^ n) x = z} := by
  obtain ⟨T, hT, lim, powers⟩ := realize_orbits s visits
  refine ⟨T,hT,lim,?_⟩
  intro i x y e B D he hD h q hq N
  rw [(powers q hq).2 i x N]
  exact target (s i) (T i) x y (lim i) e B D he hD h

#print axioms target
#print axioms target_in_every_tail
#check @target_in_every_tail
end OrbitLimit
