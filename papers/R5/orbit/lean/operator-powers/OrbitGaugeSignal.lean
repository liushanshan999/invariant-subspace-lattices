import OrbitGaugeCut
import OrbitEnergyBatch
import OrbitCarryDelivery

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open OrbitSeq OrbitField Module OrbitClosed.Energy
variable {X Y J : Type} [Fintype X] [Fintype Y] {d : ℕ}
    {F : (Y → ℂ) →ₗ[ℂ] (X → ℂ)} {g : (X → ℂ) → ℝ} {r L A w : ℝ}

def pulse (p : Scale) (r w : ℝ) (F : (Y → ℂ) →ₗ[ℂ] (X → ℂ))
    (g : (X → ℂ) → ℝ) (x : Y → ℂ) :=
  radial p r x * (w * fire (g (F x)))

def pulseCost (Y : Type) [Fintype Y] (r L A : ℝ) := radialCost Y r + 2*L*A

theorem pulse_tiny (p : Scale) (hr : 0 < r) (hl : 0 ≤ L) (ha : 0 ≤ A)
    (hw : ‖w‖ ≤ 1) (hf : ∀ x, ‖F x‖ ≤ A * ‖x‖)
    (hg : ∀ x y, ‖g x - g y‖ ≤ L * dist x y) :
    Tiny (pulse p r w F g) (pulseCost Y r L A) := by
  let u := fun x => w * fire (g (F x))
  have hu (x : Y → ℂ) : ‖u x‖ ≤ 1 := by
    unfold u
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) hw).trans
    rw [Real.norm_of_nonneg (fire_range _).1]
    exact (fire_range _).2
  have hd (x y : Y → ℂ) : ‖u x - u y‖ ≤ 2*L*A * dist x y := by
    unfold u
    rw [← mul_sub,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) hw).trans
    rw [Real.norm_eq_abs]
    apply (fire_lip _ _).trans
    rw [← Real.norm_eq_abs,mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (hg _ _).trans
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact mul_le_mul_of_nonneg_left (hf _) hl
  constructor
  · intro x
    change ‖radial p r x * u x‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hu x)).trans
      (((radial_tiny p hr).1 x).trans (le_add_of_nonneg_right (by positivity)))
  intro x y
  rw [show pulse p r w F g x - pulse p r w F g y =
      (radial p r x - radial p r y)*u x + radial p r y*(u x - u y) by
    unfold pulse u; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul (radial p r y) (u x - u y),pulseCost,add_mul]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (hu x)).trans
    ((radial_tiny p hr).2 x y)) ((mul_le_of_le_one_left (norm_nonneg _) (radial_norm p _ _)).trans
    (hd x y))

theorem pulse_supported (p : Scale) (b : Basis (J × Fin d) ℂ (X → ℂ))
    (P : Finset J → Prop) (a : J) (hr : 0 < r) (hl : 0 ≤ L) (ha : 0 ≤ A)
    (hw : ‖w‖ ≤ 1) (hf : ∀ x, ‖F x‖ ≤ A * ‖x‖)
    (hg : ∀ x y, ‖g x - g y‖ ≤ L * dist x y) (nn : ∀ x, 0 ≤ g x)
    (off : ∀ I, P I → a ∉ I → ∀ x ∈ colours b I 0, g x = 0) :
    Supported b P a F (2*r) L (1/2) (pulseCost Y r L A) (pulse p r w F g) := by
  refine ⟨pulse_tiny p hr hl ha hw hf hg,g,hg,off,?_⟩
  intro z hz
  have nz : radial p r z ≠ 0 := fun e => hz (by rw [pulse,e,zero_mul])
  refine ⟨(sup_le_size p _).trans (radial_support p hr _ nz),?_⟩
  by_contra! h
  have e : ‖g (F z)‖ ≤ 1/2 := by rw [Real.norm_of_nonneg (nn _)]; exact h.le
  exact hz (by rw [pulse,fire,cut_in (by norm_num) e,sub_self,mul_zero,mul_zero])

#print axioms pulse_tiny
#print axioms pulse_supported
#check @pulse_supported
end OrbitRows.Splice.Geo.Carry
