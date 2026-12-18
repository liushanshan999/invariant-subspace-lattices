import OrbitGaugeWrite
import OrbitGaugeLift

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open OrbitSeq OrbitField

variable {Y : Type} [Fintype Y] {p : Scale} {r ε δ C M : ℝ}
    {H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)}
    {U V : (Y → ℂ) → Act Y} {D Q : (Y → ℂ) → Y → ℂ}

def Residual (p : Scale) (r : ℝ) (H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ))
    (U : (Y → ℂ) → Act Y) (Q : (Y → ℂ) → Y → ℂ) (ε : ℝ) :=
  Both p H (fun z => U z z - (radial p r z : ℂ) • Q z) ε

theorem Residual.insert (h : Residual p r H U D ε)
    (v : Both p H (fun z => (radial p r z : ℂ) • Q z - V z z) δ) :
    Residual p r H (fun z => U z + V z) (fun z => D z + Q z) (ε+δ) := by
  unfold Residual
  have eq : (fun z => (U z + V z) z - (radial p r z : ℂ) • (D z + Q z)) =
      (fun z => (U z z - (radial p r z : ℂ) • D z) -
        ((radial p r z : ℂ) • Q z - V z z)) := by
    funext z
    rw [ContinuousLinearMap.add_apply,smul_add]
    abel
  rw [eq]
  exact Both.sub h v

theorem Residual.physical (h : Residual p r H U Q ε) (hr : 0 < r)
    (x : Y → ℂ) (hx : size p x ≤ r) : size p (U x x - Q x) ≤ ε := by
  have t := h.1.1 x
  dsimp only at t
  rwa [radial_in p hr x hx,Complex.ofReal_one,one_smul,gauge_norm] at t

theorem Residual.auxiliary [DecidableEq Y] (h : Residual p r H U Q ε)
    (hc : Chart H C) (hr : 0 < r) (bound : ∀ z, size p (H (Q z)) ≤ M)
    (pay : C/r * M ≤ δ) (x y : Y → ℂ) :
    size p (H (U x x - U y y)) ≤ size p (H (Q x - Q y)) +
      (ε+δ) * size p (H (x-y)) := by
  let G := (gauge p Y).comp H.toLinearMap
  let E := fun z => U z z - (radial p r z : ℂ) • Q z
  have exact_sum : U x x - U y y =
      (radial p r x : ℂ) • (Q x - Q y) +
        (((radial p r x - radial p r y : ℝ) : ℂ) • Q y + (E x - E y)) := by
    unfold E
    rw [Complex.ofReal_sub,smul_sub,sub_smul]
    abel
  change ‖G (U x x - U y y)‖ ≤ ‖G (Q x - Q y)‖ + (ε+δ) * ‖G (x-y)‖
  rw [exact_sum,map_add,map_add,map_smul,map_smul,add_mul,add_comm (ε * _)]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_smul,Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (radial_norm p _ _)
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ (h.2.2 x y)
  rw [norm_smul,Complex.norm_real]
  have hn := zero_le_one.trans hc.one
  exact (mul_le_mul (hc.radial_lip p hr x y) (bound y) (norm_nonneg _)
    (mul_nonneg (div_nonneg hn hr.le) (size_nonneg _ _))).trans
    ((mul_right_comm _ _ _).le.trans (mul_le_mul_of_nonneg_right pay (norm_nonneg _)))

#print axioms Residual.insert
#print axioms Residual.physical
#print axioms Residual.auxiliary
#check @Residual.auxiliary
end OrbitRows.Splice.Geo.Carry
