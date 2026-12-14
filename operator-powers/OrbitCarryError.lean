import OrbitCarryBand

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open Module OrbitField
variable {V W : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A chart may be the physical embedding, or a rescaled auxiliary
embedding. No conversion to a dimension dependent norm is used. -/
def Small (G : V →ₗ[ℂ] W) (f : V → V) (ε : ℝ) : Prop :=
  (∀ x, ‖G (f x)‖ ≤ ε) ∧ ∀ x y, ‖G (f x - f y)‖ ≤ ε * ‖G (x-y)‖

def gated (ψ : V → ℝ) (R : V → Module.End ℂ V) (x : V) : V :=
  (ψ x : ℂ) • R x x

theorem gated_error (G : V →ₗ[ℂ] W) (ψ : V → ℝ) (R : V → Module.End ℂ V)
    {A L K r : ℝ} (ha : 0 ≤ A) (hl : 0 ≤ L) (hk : 0 ≤ K) (hr : 0 ≤ r)
    (value : ∀ x v, ‖G (R x v)‖ ≤ A * ‖G v‖)
    (diff : ∀ x y v, ‖G ((R x - R y) v)‖ ≤ L * ‖G (x-y)‖ * ‖G v‖)
    (bound : ∀ x, ‖ψ x‖ ≤ 1)
    (lip : ∀ x y, ‖ψ x - ψ y‖ ≤ K * ‖G (x-y)‖)
    (supp : ∀ x, ψ x ≠ 0 → ‖G x‖ ≤ r) :
    (∀ x, ‖G (gated ψ R x)‖ ≤ A*r) ∧
      ∀ x y, ‖G (gated ψ R x - gated ψ R y)‖ ≤
        (A + L*r + K*A*r) * ‖G (x-y)‖ := by
  have off (x : V) (h : ψ x = 0) : gated ψ R x = 0 := by simp [gated,h]
  constructor
  · intro x
    by_cases h : ψ x = 0
    · rw [off x h,map_zero,norm_zero]; positivity
    rw [gated,map_smul,norm_smul,Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bound _)).trans
      ((value x x).trans (mul_le_mul_of_nonneg_left (supp x h) ha))
  have side (x y : V) (hy : ψ y ≠ 0) :
      ‖G (gated ψ R x - gated ψ R y)‖ ≤ (A + L*r + K*A*r) * ‖G (x-y)‖ := by
    have hy' := supp y hy
    have step : gated ψ R x - gated ψ R y =
        (ψ x : ℂ) • (R x (x-y) + (R x-R y) y) + ((ψ x-ψ y : ℝ) : ℂ) • R y y := by
      rw [gated,gated,map_sub,LinearMap.sub_apply,sub_add_sub_cancel,Complex.ofReal_sub,
        smul_sub,sub_smul,sub_add_sub_cancel]
    rw [step,map_add,map_smul,map_smul,map_add]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real]
    have h := (diff x y y).trans (mul_le_mul_of_nonneg_left hy' (by positivity))
    have h' := (value y y).trans (mul_le_mul_of_nonneg_left hy' ha)
    have part := (norm_add_le _ _).trans (add_le_add (value x (x-y)) h)
    refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (bound x)).trans part)
      (mul_le_mul (lip x y) h' (norm_nonneg _) (by positivity))).trans ?_
    exact le_of_eq (by ring)
  intro x y
  by_cases hy : ψ y = 0
  · by_cases hx : ψ x = 0
    · rw [off x hx,off y hy,sub_zero,map_zero,norm_zero]
      positivity
    rw [map_sub,norm_sub_rev,← map_sub,map_sub G x y,norm_sub_rev,← map_sub]
    exact side y x hx
  exact side x y hy

theorem Small.mono {G : V →ₗ[ℂ] W} {f : V → V} {ε δ : ℝ}
    (h : Small G f ε) (le : ε ≤ δ) : Small G f δ :=
  ⟨fun x => (h.1 x).trans le,fun x y =>
    (h.2 x y).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩

theorem Small.add {G : V →ₗ[ℂ] W} {f g : V → V} {ε δ : ℝ}
    (h : Small G f ε) (k : Small G g δ) : Small G (fun x => f x + g x) (ε+δ) := by
  constructor
  · intro x
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (h.1 x) (k.1 x))
  intro x y
  rw [add_sub_add_comm,map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.2 x y) (k.2 x y))

#print axioms gated_error
#print axioms Small.mono
#print axioms Small.add
#check @gated_error
end OrbitRows.Splice.Geo.Carry
