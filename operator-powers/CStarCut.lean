import CStarRow

set_option autoImplicit false
noncomputable section
namespace CStarRamp
open Finset
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The weights need only satisfy a Lyapunov inequality, not an exact series identity. -/
theorem similar_bound {a y H K : A} {d s : ℝ} (hs : 0 ≤ s)
    (wt : star a * y * a ≤ (s^2) • y) (hh : star H * H = d • y) (hk : H * K = 1) :
    0 ≤ d → ‖H * a * K‖ ≤ s := by
  intro hd
  have h : star a * (star H * H) * a ≤ (s^2) • (star H * H) := by
    rw [hh, mul_smul_comm, smul_mul_assoc, smul_comm (s^2) d]
    exact smul_le_smul_of_nonneg_left wt hd
  have hh' := conjugate_le_conjugate h K
  rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc (star K) (star H), ← star_mul,
    mul_assoc (star (H * K)), hk, star_one, one_mul] at hh'
  have hle : star (H*a*K) * (H*a*K) ≤ (s^2) • (1 : A) := by
    simpa only [star_mul, mul_assoc] using hh'
  rw [← Algebra.algebraMap_eq_smul_one] at hle
  have hn := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg s)
    (star_mul_self_nonneg _)).mpr hle
  rw [CStarRing.norm_star_mul_self, ← sq] at hn
  exact le_of_sq_le_sq hn hs

omit [PartialOrder A] [StarOrderedRing A] in
/-- Pass a row estimate from the real spectrum to the C*-algebra. -/
theorem spectrum_row {y : A} (hy : IsSelfAdjoint y) (n : ℕ)
    (f : ℕ → C(spectrum ℝ y, ℝ)) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ t, ∑ j ∈ range n, f j t ^ 2 ≤ c) :
    ‖∑ j ∈ range n, cfcHom hy (f j) * star (cfcHom hy (f j))‖ ≤ c := by
  simp only [← map_star, ← map_mul, ← map_sum]
  rw [norm_cfcHom y _ hy, ContinuousMap.norm_le _ hc]
  intro t
  simp only [ContinuousMap.sum_apply, star_trivial, ← sq, Real.norm_eq_abs]
  rw [abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
  exact bound t

theorem error_bound (a H K : A) (kh : K * H = 1)
    (f g : ℕ → A) (n : ℕ) (full : ∑ j ∈ range n, g j = 1)
    {s d : ℝ} (hs : ‖H * a * K‖ ≤ s)
    (left : ‖∑ j ∈ range n, f j * K * star (f j * K)‖ ≤ 1+d)
    (right : ‖∑ j ∈ range n, star (H * g j) * (H * g j)‖ ≤ 1) :
    ‖a - ∑ j ∈ range n, (1 - f j) * a * g j‖ ≤ Real.sqrt (1+d) * s := by
  have eq : a - ∑ j ∈ range n, (1 - f j) * a * g j =
      ∑ j ∈ range n, (f j * K) * (H * a * K) * (H * g j) := by
    rw [sub_eq_iff_eq_add, ← sum_add_distrib]
    calc
      a = ∑ j ∈ range n, a * g j := by rw [← mul_sum, full, mul_one]
      _ = _ := by
        refine sum_congr rfl fun j _ => ?_
        rw [mul_assoc (f j), ← mul_assoc K, ← mul_assoc K, kh, one_mul,
          mul_assoc (f j), mul_assoc a, ← mul_assoc K, kh, one_mul,
          sub_mul, one_mul, sub_mul, mul_assoc (f j), add_sub_cancel]
  rw [eq, Finset.sum_range]
  apply (row_bound (fun j : Fin n => f j.val * K) (fun j : Fin n => H * g j.val)
    (H * a * K)).trans
  rw [Finset.sum_range] at left right
  apply (mul_le_of_le_one_right (by positivity)
    ((Real.sqrt_le_sqrt right).trans_eq Real.sqrt_one)).trans
  exact mul_le_mul (Real.sqrt_le_sqrt left) hs (norm_nonneg _) (Real.sqrt_nonneg _)

theorem prev_continuous (d : ℝ) (i : ℕ) : Continuous (prev d i) := by
  cases i with
  | zero => exact continuous_const
  | succ i => exact cut_continuous d i

theorem factor_bounds {t d : ℝ} (ht : 0 < t) (hd : 0 < d) (u v : ℝ) :
    (u / d * (Real.sqrt (t/d))⁻¹)^2 = u^2 / (d*t) ∧
    (Real.sqrt (t/d) * (v / t))^2 = v^2 / (d*t) := by
  simp only [mul_pow, inv_pow, div_pow, Real.sq_sqrt (div_pos ht hd).le]
  constructor <;> field_simp <;> ring

def triangular (a y : A) (d : ℝ) (n : ℕ) : A :=
  ∑ j ∈ range n, (1 - cfc (fun t => prev d j t / d) y) * a *
    cfc (fun t => cut d j t / t) y

theorem finite_cut [Nontrivial A] (a y : A) (hy : 1 ≤ y)
    {s d : ℝ} (hs : 0 ≤ s) (hd : 0 < d)
    (wt : star a * y * a ≤ (s^2) • y) (n : ℕ) (wide : ‖y‖ ≤ n * d) :
    triangular a y d n ^ (n+1) = 0 ∧
      ‖a - triangular a y d n‖ ≤ Real.sqrt (1+d) * s := by
  have sa := IsSelfAdjoint.of_nonneg (zero_le_one.trans hy)
  let X := spectrum ℝ y
  have minT (t : X) : 1 ≤ t.val := (CFC.one_le_iff (R := ℝ) y sa).mp hy _ t.property
  have posT (t : X) : 0 < t.val := zero_lt_one.trans_le (minT t)
  have maxT (t : X) : t.val ≤ n*d :=
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact
      (spectrum.norm_le_norm_of_mem t.property).trans wide)
  let φ := cfcHom (R := ℝ) sa
  let h : C(X,ℝ) := ⟨fun t => Real.sqrt (t.val/d),
    (continuous_subtype_val.div_const d).sqrt⟩
  have hp (t : X) : h t ≠ 0 := (Real.sqrt_pos.mpr (div_pos (posT t) hd)).ne'
  let k : C(X,ℝ) := ⟨fun t => (h t)⁻¹, h.continuous.inv₀ hp⟩
  let f (j : ℕ) : C(X,ℝ) := ⟨fun t => prev d j t.val / d,
    ((prev_continuous d j).comp continuous_subtype_val).div_const d⟩
  let g (j : ℕ) : C(X,ℝ) := ⟨fun t => cut d j t.val / t.val,
    ((cut_continuous d j).comp continuous_subtype_val).div continuous_subtype_val
      (fun t => (posT t).ne')⟩
  have hk : h * k = 1 := by
    ext t
    exact mul_inv_cancel₀ (hp t)
  have hh : star (φ h) * φ h = d⁻¹ • y := by
    have u : star h * h = d⁻¹ • (ContinuousMap.id ℝ).restrict X := by
      ext t
      change Real.sqrt (t.val/d) * Real.sqrt (t.val/d) = d⁻¹ * t.val
      rw [← sq, Real.sq_sqrt (div_pos (posT t) hd).le, div_eq_inv_mul]
    rw [← map_star, ← map_mul, u, map_smul]
    exact congrArg (d⁻¹ • ·) (cfcHom_id (R := ℝ) sa)
  have sim := similar_bound hs wt hh (show φ h * φ k = 1 by rw [← map_mul, hk, map_one])
    (inv_nonneg.mpr hd.le)
  have formula : triangular a y d n = ∑ j ∈ range n, (1 - φ (f j)) * a * φ (g j) := by
    apply sum_congr rfl
    intro j _
    rw [cfc_apply _ y sa ((prev_continuous d j).div_const d).continuousOn,
      cfc_apply (fun t => cut d j t / t) y sa ((cut_continuous d j).continuousOn.div continuousOn_id
        fun t ht => (posT ⟨t,ht⟩).ne')]
    rfl
  rw [formula]
  constructor
  · apply ramp_nil
    intro i j hij
    have gap : g i * (1 - f j) = 0 := by
      ext t
      change cut d i t.val / t.val * (1 - prev d j t.val / d) = 0
      rw [← div_self hd.ne', ← sub_div, div_mul_div_comm, cut_gap hd.le hij, zero_div]
    rw [← map_one φ, ← map_sub, ← map_mul, gap, map_zero]
  have allT (t : X) := normalized hd (minT t) n (maxT t)
  have full : ∑ j ∈ range n, φ (g j) = 1 := by
    rw [← map_sum, ← map_one φ]
    congr 1
    ext t
    rw [ContinuousMap.sum_apply]
    exact (allT t).1
  refine error_bound a (φ h) (φ k) (by rw [← map_mul, mul_comm, hk, map_one])
    (fun i => φ (f i)) (fun i => φ (g i)) n full sim ?_ ?_
  · simp only [← map_mul]
    apply spectrum_row sa n (fun j => f j * k) (by positivity)
    intro t
    simpa only [ContinuousMap.mul_apply, f, k, h, ContinuousMap.coe_mk,
      (factor_bounds (posT t) hd _ 0).1] using (allT t).2.1
  · have st (j : ℕ) : star (φ h * φ (g j)) = φ h * φ (g j) := by
      rw [← map_mul, ← map_star, star_trivial]
    have hb := spectrum_row sa n (fun j => h * g j) zero_le_one (by
      intro t
      simp only [ContinuousMap.mul_apply, h, g, ContinuousMap.coe_mk,
        (factor_bounds (posT t) hd 0 _).2]
      exact (allT t).2.2)
    change ‖∑ j ∈ range n, φ (h * g j) * star (φ (h * g j))‖ ≤ 1 at hb
    simpa only [map_mul, st] using hb

#print axioms similar_bound
#print axioms spectrum_row
#print axioms error_bound
#print axioms prev_continuous
#print axioms factor_bounds
#print axioms finite_cut
end CStarRamp
