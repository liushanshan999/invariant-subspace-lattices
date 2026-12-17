import OrbitGaugeChart

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open OrbitSeq OrbitField
variable {Y : Type} [Fintype Y] (p : Scale) {r : ℝ}

def radial (r : ℝ) (x : Y → ℂ) : ℝ := cut r (size p x)

theorem radial_norm (r : ℝ) (x : Y → ℂ) : ‖radial p r x‖ ≤ 1 := by
  rw [radial,Real.norm_eq_abs,abs_of_nonneg (cut_range _ _).1]
  exact (cut_range _ _).2

theorem radial_in (hr : 0 < r) (x : Y → ℂ) (hx : size p x ≤ r) :
    radial p r x = 1 := cut_in hr (by rwa [Real.norm_of_nonneg (size_nonneg _ _)])

theorem radial_support (hr : 0 < r) (x : Y → ℂ) (hx : radial p r x ≠ 0) :
    size p x ≤ 2*r := by
  by_contra! h
  exact hx (cut_out hr (by rw [Real.norm_of_nonneg (size_nonneg _ _)]; exact h.le))

theorem radial_lip (hr : 0 < r) (x y : Y → ℂ) :
    ‖radial p r x - radial p r y‖ ≤ 1/r * size p (x-y) := by
  rw [radial,radial,Real.norm_eq_abs,div_mul_eq_mul_div,one_mul]
  apply (cut_lip hr _ _).trans
  apply div_le_div_of_nonneg_right _ hr.le
  rw [Real.norm_eq_abs,← gauge_norm,← gauge_norm,← gauge_norm,map_sub]
  exact abs_norm_sub_norm_le _ _

def radialCost (Y : Type) [Fintype Y] (r : ℝ) := 1 + 1/r * Fintype.card Y

theorem radial_tiny (hr : 0 < r) : Tiny (radial p r : (Y → ℂ) → ℝ) (radialCost Y r) := by
  refine ⟨fun x => (radial_norm p r x).trans (le_add_of_nonneg_right (by positivity)),?_⟩
  intro x y
  apply (radial_lip p hr x y).trans
  rw [dist_eq_norm,radialCost,add_mul,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (size_le_sup p _) (by positivity : 0 ≤ 1/r)).trans
    (le_add_of_nonneg_left (by positivity))

variable [DecidableEq Y] {C : ℝ} {H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)}

theorem Chart.radial_lip (h : Chart H C) (hr : 0 < r) (x y : Y → ℂ) :
    ‖radial p r x - radial p r y‖ ≤ C/r * size p (H (x-y)) := by
  apply (Carry.radial_lip p hr x y).trans
  rw [show C/r = 1/r*C by ring,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.backward p _) (by positivity)

theorem Chart.radial_support (h : Chart H C) (hr : 0 < r) (x : Y → ℂ)
    (hx : radial p r x ≠ 0) : size p (H x) ≤ C*(2*r) :=
  (h.forward p _).trans (mul_le_mul_of_nonneg_left (Carry.radial_support p hr x hx)
    (zero_le_one.trans h.one))

#print axioms radial_norm
#print axioms radial_in
#print axioms radial_support
#print axioms radial_lip
#print axioms radial_tiny
#print axioms Chart.radial_lip
#print axioms Chart.radial_support
#check @Chart.radial_lip
end OrbitRows.Splice.Geo.Carry
