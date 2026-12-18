import JoinPrice
import OrbitRows

set_option autoImplicit false
noncomputable section
namespace OrbitInsert
open OrbitRows JoinPrice JoinInterpolation Finset
variable {ι : Type} [Fintype ι]

/-- Two distinct, nonzero nodes for each colour, all in the closed unit disc. -/
def nodes (j : ι × Bool) : ℂ := (((Fintype.equivFin (ι × Bool) j).val : ℂ) + 1)⁻¹

theorem node_facts : Function.Injective (nodes (ι := ι)) ∧
    (∀ j : ι × Bool, nodes j ≠ 0) ∧ (∀ j : ι × Bool, ‖nodes j‖ ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    apply (Fintype.equivFin (ι × Bool)).injective
    apply Fin.ext
    unfold nodes at h
    exact_mod_cast add_right_cancel (inv_injective h)
  · intro i
    apply inv_ne_zero
    exact_mod_cast Nat.succ_ne_zero (Fintype.equivFin (ι × Bool) i).val
  · intro i
    unfold nodes
    rw [norm_inv, ← Nat.cast_succ, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by simp)

theorem band {I : Finset ℕ} {B d P : ℕ} (hp : 0 < P)
    (hI : ∀ l ∈ I, B ≤ l ∧ l < d) (j : ℕ) (hj : j ∈ degrees I B P) :
    P ≤ j ∧ j < d * P := by
  obtain ⟨⟨l,s⟩,h,rfl⟩ := mem_image.mp hj
  obtain ⟨hl,hs⟩ := mem_product.mp h
  change l ∈ I at hl
  change s ∈ slots B at hs
  obtain ⟨hs₀,hs₁⟩ := slot_bounds hs
  obtain ⟨hl₀,hl₁⟩ := hI _ hl
  change P ≤ l + (P-1)*s ∧ l + (P-1)*s < d*P
  have lo : P-1 ≤ (P-1)*s := Nat.le_mul_of_pos_right _ hs₀
  have hi := Nat.mul_le_mul_left (P-1) (hs₁.trans hl₀)
  have eq : l + (P-1)*l = l*P := by
    rw [Nat.sub_mul,one_mul,mul_comm P l]
    have := Nat.le_mul_of_pos_right l hp
    omega
  have := Nat.mul_lt_mul_of_pos_right hl₁ hp
  omega

variable [DecidableEq ι]

def coeffMap (u : ι → ℂ) (w : ℂ) (P : ℕ) (I : Finset ℕ) :
    (ℕ → ι → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun t := coefficient u t w P I
  map_add' t v := by
    funext j
    simp only [coefficient,raw,weights,Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' z t := by
    funext j
    simp only [coefficient,raw,weights,Pi.smul_apply,smul_eq_mul, RingHom.id_apply,
      mul_assoc,← mul_sum]

/-- The total expense is independent of the row length P. -/
def bill (u : ι → ℂ) (I : Finset ℕ) (M : ℝ) :=
  ∑ p ∈ terms I (Fintype.card ι), M * ∑ i, ‖(cardPoly u i).coeff p.2‖

theorem small_coeff (u : ι → ℂ) (t : ℕ → ι → ℂ) (w : ℂ) (P : ℕ) (I : Finset ℕ)
    {M : ℝ} (hw : 1 ≤ ‖w‖) (ht : ∀ l ∈ I, ∀ i, ‖t l i‖ ≤ M) :
    (∑ j ∈ degrees I (Fintype.card ι) P, ‖coeffMap u w P I t j‖) ≤ bill u I M * ‖w‖⁻¹ := by
  have hm : ∀ p ∈ terms I (Fintype.card ι), exponent P p ∈ degrees I (Fintype.card ι) P :=
    fun _ hp => mem_image_of_mem _ hp
  unfold bill
  rw [sum_mul,← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun j _ => ?_
  change ‖coefficient u t w P I j‖ ≤ _
  unfold coefficient
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
  rw [raw, norm_mul, norm_inv, norm_pow]
  have cost := weight_bound u (t p.1) p.2 (ht _ h₁)
  exact mul_le_mul cost (inv_anti₀ (zero_lt_one.trans_le hw)
    (le_self_pow₀ hw (slot_bounds h₂).1.ne')) (by positivity) ((norm_nonneg _).trans cost)

#print axioms node_facts
#print axioms band
#print axioms small_coeff
end OrbitInsert
