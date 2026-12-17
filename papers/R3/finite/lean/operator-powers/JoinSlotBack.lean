import JoinWindow

set_option autoImplicit false
noncomputable section
namespace JoinSlotBack
open JoinLayer JoinSlots JoinSlotFrame JoinWindow

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d n : ℕ}

def back (n : ℕ) : Slots K n →L[ℂ] K := (1/2 : ℂ) • (left n + right n)

theorem bound (hn : 0 < n) : ‖back (K := K) n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [back, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, norm_smul,
    norm_div, norm_one, Complex.norm_two, one_mul]
  have h : ‖left n x‖ + ‖right n x‖ ≤ 2 * ‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [energy hn x, sq_nonneg (‖left n x‖ - ‖right n x‖)]
  linarith only [(norm_add_le _ _).trans h]

theorem fixed (hn : 0 < n) (x : K) : back n (embed hn x) = x := by
  rw [back, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, left_embed,
    right_embed, ← two_smul ℂ x, ← mul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),
    one_smul]

variable {ι : Type} [Fintype ι] {F : ι → Type}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
  [∀ i, FiniteDimensional ℂ (F i)] {p : Layer F K d}
  {W : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n} {γ δ : ℝ}
  (h : p.Lifted W γ δ)

theorem grow (i : ι) {x : K} (hx : x ∈ colour p i) :
    embed h.many x ∈ colour h.next i := by
  obtain ⟨z,rfl⟩ := hx
  let a : ℂ := (Real.sqrt 2 : ℝ)
  refine ⟨a⁻¹ • (first n z + last n z), PiLp.ext fun j => ?_⟩
  change p.inc i (a⁻¹ • ((if j = 0 then z else 0) + (if j = Fin.last n then z else 0))) =
    a⁻¹ • ((if j = 0 then p.inc i z else 0) + (if j = Fin.last n then p.inc i z else 0))
  split <;> split <;> simp

theorem back_colour (i : ι) {x : Slots K n} (hx : x ∈ colour h.next i) :
    back n x ∈ colour p i := by
  obtain ⟨z,rfl⟩ := hx
  let a : ℂ := (Real.sqrt 2 : ℝ)
  refine ⟨(1/2:ℂ) • (a • z 0 + a • z (Fin.last n)),?_⟩
  change p.inc i _ = (1/2:ℂ) • (a • p.inc i (z 0) + a • p.inc i (z (Fin.last n)))
  rw [map_smul, map_add, map_smul, map_smul]

theorem back_cut {L : Type} (below : ι → L → Prop) (a : L)
    {x : Slots K n} (hx : x ∈ cut h.next below a) :
    back n x ∈ cut p below a := by
  have sub : cut h.next below a ≤ (cut p below a).comap (back n).toLinearMap := by
    refine iSup_le fun i => iSup_le fun hi => ?_
    intro y hy
    exact (le_iSup₂ (f := fun j (_ : below j a) => colour p j) i hi :
      colour p i ≤ cut p below a) (back_colour h i hy)
  exact sub hx

#print axioms bound
#print axioms fixed
#print axioms grow
#print axioms back_colour
#print axioms back_cut
#check @back_cut
end JoinSlotBack
