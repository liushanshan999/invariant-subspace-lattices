import JoinEnds

set_option autoImplicit false
noncomputable section
namespace JoinSlotFrame
open JoinSlots JoinEnds Finset
open scoped InnerProductSpace
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {n : ℕ}

private def c : ℂ := (Real.sqrt 2 : ℝ)

private theorem c_sq : c^2 = 2 := by
  rw [c, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]

private theorem c_ne : c ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

private theorem norm_sq : ‖c‖^2 = 2 := by
  rw [c, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]

private theorem sep (hn : 0 < n) : (0 : Fin (n+1)) ≠ Fin.last n := by
  intro h
  have : 0 = n := congrArg Fin.val h
  omega

def left (n : ℕ) : Slots K n →L[ℂ] K := c • PiLp.proj 2 (fun _ : Fin (n+1) => K) 0
def right (n : ℕ) : Slots K n →L[ℂ] K := c • PiLp.proj 2 (fun _ : Fin (n+1) => K) (Fin.last n)

private def joint (n : ℕ) (x : K) := c⁻¹ • (first n x + last n x)

private theorem at_slot (n : ℕ) (x : K) (i : Fin (n+1)) :
    joint n x i = c⁻¹ • ((if i = 0 then x else 0) + (if i = Fin.last n then x else 0)) := rfl

private theorem joint_norm (hn : 0 < n) (x : K) : ‖joint n x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, ← sum_subset (subset_univ ({0, Fin.last n} : Finset (Fin (n+1))))]
  · rw [sum_pair (sep hn)]
    simp only [at_slot, if_pos, if_neg (sep hn), if_neg (sep hn).symm, add_zero, zero_add,
      norm_smul, norm_inv, mul_pow, inv_pow, norm_sq]
    ring
  · intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    simp [at_slot, hi.1, hi.2]

def embed (hn : 0 < n) : K →ₗᵢ[ℂ] Slots K n where
  toFun := joint n
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply, at_slot]
    split <;> split <;> simp [smul_add, add_add_add_comm]
  map_smul' a x := by
    apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply, at_slot, RingHom.id_apply]
    split <;> split <;> simp [smul_add, smul_comm c⁻¹ a]
  norm_map' := joint_norm hn

theorem embed_norm (hn : 0 < n) (x : K) : ‖embed hn x‖ = ‖x‖ := (embed hn).norm_map x

theorem left_embed (hn : 0 < n) (x : K) : left n (embed hn x) = x := by
  change c • joint n x 0 = x
  rw [at_slot, if_pos rfl, if_neg (sep hn), add_zero, smul_inv_smul₀ c_ne]

theorem right_embed (hn : 0 < n) (x : K) : right n (embed hn x) = x := by
  change c • joint n x (Fin.last n) = x
  rw [at_slot, if_neg (sep hn).symm, if_pos rfl, zero_add, smul_inv_smul₀ c_ne]

theorem energy (hn : 0 < n) (x : Slots K n) :
    ‖left n x‖^2 + ‖right n x‖^2 ≤ 2 * ‖x‖^2 := by
  change ‖c • x 0‖^2 + ‖c • x (Fin.last n)‖^2 ≤ _
  rw [norm_smul, norm_smul, mul_pow, mul_pow, norm_sq, ← mul_add, PiLp.norm_sq_eq_of_L2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h := sum_le_sum_of_subset_of_nonneg (f := fun i => ‖x i‖^2)
    (subset_univ ({0, Fin.last n} : Finset (Fin (n+1)))) (fun _ _ _ => sq_nonneg _)
  rwa [sum_pair (sep hn)] at h

theorem pairing (hn : 0 < n) (U V : K →L[ℂ] K) (x y : Slots K n) :
    ⟪delta n U V x,y⟫_ℂ =
      (⟪U (left n x),left n y⟫_ℂ + ⟪V (right n x),right n y⟫_ℂ)/2 := by
  rw [PiLp.inner_apply, ← sum_subset (subset_univ ({0, Fin.last n} : Finset (Fin (n+1))))]
  · rw [sum_pair (sep hn), delta_apply, if_pos rfl, delta_apply, if_neg (sep hn).symm, if_pos rfl]
    have conj : starRingEnd ℂ c = c := Complex.conj_ofReal _
    simp only [left, right, ContinuousLinearMap.smul_apply, PiLp.proj_apply,
      map_smul, inner_smul_left, inner_smul_right, conj, ← mul_assoc, ← sq, c_sq]
    ring
  · intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    simp [delta_apply, hi.1, hi.2]

#print axioms embed_norm
#print axioms left_embed
#print axioms right_embed
#print axioms energy
#print axioms pairing
end JoinSlotFrame
