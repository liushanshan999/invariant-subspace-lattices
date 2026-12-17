import OrbitGeoTail

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Finset

/-- A single positive scale works for a finite collection of rectangular maps,
including empty row or column types. -/
theorem common_scale {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y] [DecidableEq X]
    (F : I → (X → ℂ) →ₗ[ℂ] (Y → ℂ)) {ε : ℝ} (he : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ s < ε ∧ ∀ i, Bound (fun x => (s:ℂ) • F i (unitCol x)) ε := by
  let c (i : I) (x : X) := ∑ y, ‖F i (unitCol x) y‖
  have hc (i : I) (x : X) : 0 ≤ c i x := sum_nonneg fun _ _ => norm_nonneg _
  let K := ∑ i : I, ∑ x, c i x
  have hk : 0 ≤ K := sum_nonneg fun i _ => sum_nonneg fun x _ => hc i x
  let s := ε/(2+K)
  have hs : 0 < s := div_pos he (by positivity)
  have eq : s * (2+K) = ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨s,hs,by linarith only [eq,hs,mul_nonneg hs.le hk],?_⟩
  intro i
  have hi : ∑ x, c i x ≤ K :=
    single_le_sum (fun j _ => sum_nonneg fun x _ => hc j x) (mem_univ i)
  have h : Bound (fun x => F i (unitCol x)) K := by
    constructor
    · intro x
      exact (single_le_sum (fun u _ => hc i u) (mem_univ x)).trans hi
    intro y
    exact (sum_le_sum fun x _ => single_le_sum
      (fun z _ => norm_nonneg (F i (unitCol x) z)) (mem_univ y)).trans hi
  apply Bound.mono (h.scale (s:ℂ))
  rw [Complex.norm_real,Real.norm_of_nonneg hs.le]
  linarith only [eq,hs]

variable {J X : Type} {d H l : ℕ} (b : Basis (J × Fin d) ℂ (X → ℂ))
    (len : H+l = d) (s t : ℂ)

/-- Read the embedded coordinates by undoing the diagonal weights. -/
def tailRead (a : J) : (X → ℂ) →ₗ[ℂ] (Fin l → ℂ) :=
  LinearMap.pi fun i => (s * (t⁻¹)^i.val)⁻¹ • b.coord (a,pos len i)

theorem left_inverse (hs : s ≠ 0) (ht : t ≠ 0) (a : J) :
    Function.LeftInverse (tailRead b len s t a) (intoTail b len s t a) := by
  classical
  suffices (tailRead b len s t a).comp (intoTail b len s t a) = LinearMap.id
    from fun v => LinearMap.congr_fun this v
  apply (Pi.basisFun ℂ (Fin l)).ext
  intro i
  rw [LinearMap.comp_apply,intoTail,Basis.constr_basis,LinearMap.id_apply,piece]
  funext j
  change (s * (t⁻¹)^j.val)⁻¹ *
    b.repr ((s * (t⁻¹)^i.val) • b (a,pos len i)) (a,pos len j) = _
  by_cases e : i = j
  · subst j
    simpa [Pi.basisFun_apply] using
      inv_mul_cancel₀ (mul_ne_zero hs (pow_ne_zero i.val (inv_ne_zero ht)))
  have ne : pos len i ≠ pos len j := fun h =>
    e (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
  simp [Pi.basisFun_apply,ne,Ne.symm e]

theorem into_injective (hs : s ≠ 0) (ht : t ≠ 0) (a : J) :
    Function.Injective (intoTail b len s t a) :=
  (left_inverse b len s t hs ht a).injective

#print axioms common_scale
#print axioms left_inverse
#print axioms into_injective
end OrbitRows.Splice.Geo
