import OrbitPower
import OrbitTail

set_option autoImplicit false
noncomputable section
namespace OrbitLimit
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Finite sections are extended by zero. Only the restrictions to earlier
heads are compared. The auxiliary-coordinate estimates are needed upstream
to supply the power bounds, not for the existence of the strong limit. -/
structure Sections (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  P : ℕ → E → E
  S : ℕ → E →L[ℂ] E
  w : ℕ → ℝ
  C : ℝ
  vanish : Tendsto w atTop (𝓝 0)
  pos : ∀ m, 0 ≤ w m
  bound : ∀ m, ‖S m‖ ≤ C
  trunc : ∀ x, Tendsto (fun m => P m x) atTop (𝓝 x)
  step : ∀ n j, n ≤ j → ∀ x,
    dist (S (j+1) (P n x)) (S j (P n x)) ≤ (w j - w (j+1)) * ‖x‖

namespace Sections
variable (s : Sections E)

theorem on_head (n m : ℕ) (hn : n ≤ m) (x : E) :
    dist (s.S m (s.P n x)) (s.S n (s.P n x)) ≤ (s.w n - s.w m) * ‖x‖ := by
  induction m, hn using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    refine (dist_triangle _ (s.S j (s.P n x)) _).trans ?_
    have h := add_le_add (s.step n j hj x) ih
    rw [← add_mul, add_comm (s.w j - s.w (j+1)), sub_add_sub_cancel] at h
    exact h

theorem pointwise_cauchy (x : E) : CauchySeq (fun n => s.S n x) := by
  let b := fun n => s.C * ‖x - s.P n x‖ + s.w n * ‖x‖
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b] using ((((tendsto_const_nhds (x := x)).sub (s.trunc x)).norm.const_mul
      s.C).add (s.vanish.mul_const ‖x‖))
  have h (n m : ℕ) (hn : n ≤ m) :
      dist (s.S m x) (s.S n (s.P n x)) ≤ b n := by
    refine (dist_triangle _ (s.S m (s.P n x)) _).trans (add_le_add ?_ ?_)
    · rw [dist_eq_norm, ← map_sub]
      exact ((s.S m).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (s.bound m) (norm_nonneg _))
    · exact (s.on_head n m hn x).trans
        (mul_le_mul_of_nonneg_right (sub_le_self _ (s.pos m)) (norm_nonneg _))
  apply cauchySeq_of_le_tendsto_0 (fun n => b n + b n)
  · intro i j n hi hj
    exact (dist_triangle_right _ _ (s.S n (s.P n x))).trans (add_le_add (h n i hi) (h n j hj))
  · simpa using hb.add hb

theorem realize [CompleteSpace E] :
    ∃ T : E →L[ℂ] E, ‖T‖ ≤ s.C ∧ (∀ x, Tendsto (fun n => s.S n x) atTop (𝓝 (T x))) ∧
      ∀ n x, dist (T (s.P n x)) (s.S n (s.P n x)) ≤ s.w n * ‖x‖ := by
  choose F hF using fun x => cauchySeq_tendsto_of_complete (s.pointwise_cauchy x)
  let L : E →ₗ[ℂ] E :=
    { toFun := F
      map_add' := fun x y => tendsto_nhds_unique (hF (x+y)) (by
        simpa only [map_add] using (hF x).add (hF y))
      map_smul' := fun a x => tendsto_nhds_unique (hF (a • x)) (by
        simpa only [map_smul, RingHom.id_apply] using (hF x).const_smul a) }
  have hL (x : E) : ‖L x‖ ≤ s.C * ‖x‖ :=
    le_of_tendsto' (hF x).norm fun m => ((s.S m).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (s.bound m) (norm_nonneg _))
  refine ⟨L.mkContinuous s.C hL, ContinuousLinearMap.opNorm_le_bound _
    ((norm_nonneg _).trans (s.bound 0)) hL, hF, fun n x => ?_⟩
  apply le_of_tendsto ((hF (s.P n x)).dist (tendsto_const_nhds (x := s.S n (s.P n x))))
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (s.on_head n m hm x).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (s.pos m)) (norm_nonneg _))

/-- The exponent is fixed before taking the strong limit. -/
theorem fixed_power (T : E →L[ℂ] E)
    (ht : ∀ x, Tendsto (fun j => s.S j x) atTop (𝓝 (T x))) (n : ℕ) :
    ∀ x, Tendsto (fun j => (s.S j ^ n) x) atTop (𝓝 ((T ^ n) x)) := by
  induction n with
  | zero => intro x; simp only [pow_zero, ContinuousLinearMap.one_apply]; exact tendsto_const_nhds
  | succ n ih =>
    intro x
    simp only [pow_succ']
    exact OrbitPower.strong_mul s.S (fun j => s.S j ^ n) T (T ^ n) s.C s.bound ht ih x

/-- A finite-section estimate at each selected exponent, valid on every
sufficiently late section, suffices. The threshold may depend on `k`. -/
theorem selected (T : E →L[ℂ] E)
    (ht : ∀ x, Tendsto (fun j => s.S j x) atTop (𝓝 (T x)))
    (q : ℕ) (m n : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (a b : ℂ) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (control : ∀ k, ∀ᶠ j in atTop, ‖(s.S j ^ q) ^ n k‖ ≤ 21 ∧
      ∀ x, dist (((s.S j ^ q) ^ n k) (s.P (m k) x))
        (a • s.P (m k) x + b • s.S j (s.P (m k) x)) ≤ e k * ‖x‖) :
    (∀ k, ‖(T ^ q) ^ n k‖ ≤ 21) ∧
      ∀ x, Tendsto (fun k => ((T ^ q) ^ n k) x) atTop (𝓝 (a • x + b • T x)) := by
  have hp (k : ℕ) (x : E) : Tendsto (fun j => ((s.S j ^ q) ^ n k) x)
      atTop (𝓝 (((T ^ q) ^ n k) x)) := by
    simpa only [pow_mul] using s.fixed_power T ht (q * n k) x
  have hb (k : ℕ) : ‖(T ^ q) ^ n k‖ ≤ 21 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    apply le_of_tendsto (hp k x).norm
    filter_upwards [control k] with j hj
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hj.1 (norm_nonneg _))
  let U : E →L[ℂ] E := a • (1 : E →L[ℂ] E) + b • T
  refine ⟨hb, OrbitTail.from_heads (fun k => (T ^ q) ^ n k) U
    (fun k => s.P (m k)) 21 (fun x => (s.trunc x).comp hm) hb ?_⟩
  intro x
  refine squeeze_zero_norm (fun k => ?_) (show Tendsto (fun k => e k * ‖x‖)
    atTop (𝓝 0) by simpa using he.mul_const ‖x‖)
  rw [← dist_eq_norm]
  apply le_of_tendsto ((hp k (s.P (m k) x)).dist
    ((tendsto_const_nhds (x := a • s.P (m k) x)).add
      ((ht (s.P (m k) x)).const_smul b)))
  filter_upwards [control k] with j hj
  exact hj.2 x

end Sections

variable {I : Type} {F : I → Type} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℂ (F i)]

/-- The section and iteration indices are shared by all spaces. Input data
involve only finite-section powers, never the limiting operator. -/
def Visits (s : ∀ i, Sections (F i)) (q : ℕ) : Prop :=
  ∀ a b : ℂ, ‖a‖ + ‖b‖ ≤ 2 → ∃ m n : ℕ → ℕ,
    Tendsto m atTop atTop ∧ Tendsto n atTop atTop ∧
    ∀ i, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ k, ∀ᶠ j in atTop, ‖((s i).S j ^ q) ^ n k‖ ≤ 21 ∧
        ∀ x, dist ((((s i).S j ^ q) ^ n k) ((s i).P (m k) x))
          (a • (s i).P (m k) x + b • (s i).S j ((s i).P (m k) x)) ≤ e k * ‖x‖

open Polynomial

/-- The same family of limits works for every positive power. -/
theorem realize_orbits [∀ i, CompleteSpace (F i)] (s : ∀ i, Sections (F i))
    (visits : ∀ q : ℕ, 0 < q → Visits s q) :
    ∃ T : ∀ i, F i →L[ℂ] F i,
      (∀ i, ‖T i‖ ≤ (s i).C) ∧
      (∀ i x, Tendsto (fun j => (s i).S j x) atTop (𝓝 (T i x))) ∧
      ∀ q : ℕ, 0 < q → (∀ p, OrbitPower.Approx T q p) ∧
        ∀ i (x : F i) (N : ℕ), closure {y | ∃ n : ℕ, N ≤ n ∧ ((T i ^ q) ^ n) x = y} =
          closure (Set.range fun p : ℂ[X] => aeval (T i) p x) := by
  choose T hT using fun i => (s i).realize
  refine ⟨T, fun i => (hT i).1, fun i => (hT i).2.1, fun q hq => ?_⟩
  have powers : ∀ p, OrbitPower.Approx T q p := by
    apply OrbitPower.polynomial_powers
    intro a b hab
    obtain ⟨m,n,hm,hn,h⟩ := visits q hq a b hab
    choose e he using h
    have strong := fun i => (s i).selected (T i) (hT i).2.1 q m n hm a b
      (e i) (he i).1 (he i).2
    exact ⟨n,hn,fun i => (strong i).1,fun i => (strong i).2⟩
  exact ⟨powers, OrbitPower.tail_closure T q powers⟩

/-- Equality of all finite-section coefficients survives the passage to the
limit, even when the spaces and their norms are different. -/
theorem common_entries [Nonempty I] (s : ∀ i, Sections (F i))
    (T : ∀ i, F i →L[ℂ] F i)
    (lim : ∀ i x, Tendsto (fun j => (s i).S j x) atTop (𝓝 (T i x)))
    (vec : ∀ i, ℕ → F i) (coord : ∀ i, ℕ → F i →L[ℂ] ℂ)
    (A : ℕ → ℕ → ℕ → ℂ)
    (entries : ∀ i j r c, coord i r ((s i).S j (vec i c)) = A j r c) :
    ∃ M : ℕ → ℕ → ℂ, (∀ r c, Tendsto (fun j => A j r c) atTop (𝓝 (M r c))) ∧
       ∀ i r c, coord i r (T i (vec i c)) = M r c := by
  have hc (i : I) (r c : ℕ) : Tendsto (fun j => A j r c) atTop
      (𝓝 (coord i r (T i (vec i c)))) := by
    simpa only [Function.comp_def, entries] using
      ((coord i r).continuous.tendsto _).comp (lim i (vec i c))
  obtain ⟨i₀⟩ := ‹Nonempty I›
  exact ⟨_, hc i₀, fun i r c => tendsto_nhds_unique (hc i r c) (hc i₀ r c)⟩

#print axioms Sections.on_head
#print axioms Sections.pointwise_cauchy
#print axioms Sections.realize
#print axioms Sections.fixed_power
#print axioms Sections.selected
#print axioms realize_orbits
#print axioms common_entries
#check @realize_orbits
end OrbitLimit
