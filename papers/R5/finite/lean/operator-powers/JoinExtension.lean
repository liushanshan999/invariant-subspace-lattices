import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace JoinExtension
open Module Finset Submodule

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
abbrev Op (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E

/-- The corner condition will be checked in the last orthogonal slot. -/
structure Rect (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (d D : ℕ) where
  X : Op E
  Y : Op E
  b : E
  hd : 0 < d
  hD : 0 < D
  dim : finrank ℂ E = d * D
  comm : Commute X Y
  xnil : X^d = 0
  ynil : Y^D = 0
  corner : (X^(d-1) * Y^(D-1)) b ≠ 0

variable {d D : ℕ}
namespace Rect
variable (a : Rect E d D)

def vec (r s : ℕ) := (a.X^r * a.Y^s) a.b

def grid (i : Fin d × Fin D) := a.vec i.1.val i.2.val

theorem translate (u v r s : ℕ) : (a.X^u * a.Y^v) (a.vec r s) = a.vec (u+r) (v+s) := by
  unfold vec
  rw [← ContinuousLinearMap.mul_apply, pow_add, pow_add, mul_assoc, ← mul_assoc (a.Y^v),
    ((a.comm.pow_left r).pow_right v).symm.eq, mul_assoc, mul_assoc]

theorem outside {r s : ℕ} (h : d ≤ r ∨ D ≤ s) : a.vec r s = 0 := by
  unfold vec
  rcases h with h|h
  · rw [pow_eq_zero_of_le h a.xnil, zero_mul, ContinuousLinearMap.zero_apply]
  · rw [pow_eq_zero_of_le h a.ynil, mul_zero, ContinuousLinearMap.zero_apply]

/-- Applying complementary powers to a term of minimal total degree separates it. -/
theorem independent : LinearIndependent ℂ a.grid := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  by_contra hj
  let s := univ.filter fun i => c i ≠ 0
  obtain ⟨i, hi, hmin⟩ := exists_min_image s (fun i => i.1.val + i.2.val)
    ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have hne := (mem_filter.mp hi).2
  let P := a.X^(d-1-i.1.val) * a.Y^(D-1-i.2.val)
  have h := congrArg (fun v => P v) hc
  dsimp only at h
  rw [map_sum, map_zero, sum_eq_single_of_mem i (mem_univ _)] at h
  · unfold P grid at h
    rw [map_smul, translate, Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h
    exact (smul_ne_zero hne a.corner) h
  · intro k _ hk
    by_cases hz : c k = 0
    · rw [hz, zero_smul, map_zero]
    have hle := hmin k (mem_filter.mpr ⟨mem_univ _, hz⟩)
    have diff : i.1.val < k.1.val ∨ i.2.val < k.2.val := by
      by_contra! bad
      exact hk (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    unfold P grid
    rw [map_smul, translate, a.outside (by omega), smul_zero]

variable [FiniteDimensional ℂ E]

def basis : Basis (Fin d × Fin D) ℂ E :=
  Basis.mk a.independent (a.independent.span_eq_top_of_card_eq_finrank' (by simp [a.dim])).ge

/-- R links the end of a column to the next column, including a zero at the final end. -/
def nextVec (i : Fin d × Fin D) := if i.1.val + 1 = d then a.vec 0 (i.2.val + 1) else 0

def link : Op E := LinearMap.toContinuousLinearMap (a.basis.constr ℂ a.nextVec)

private theorem basis_at (i : Fin d × Fin D) : a.basis i = a.grid i := by
  rw [basis, Basis.coe_mk]

private theorem link_at (i : Fin d × Fin D) : a.link (a.grid i) = a.nextVec i := by
  rw [← a.basis_at]
  change (a.basis.constr ℂ a.nextVec) (a.basis i) = _
  exact a.basis.constr_basis ℂ a.nextVec i

def turn (ε : ℂ) := a.X + ε • a.link

theorem step (ε : ℂ) {r s : ℕ} (hr : r < d) (hs : s < D) :
    a.turn ε (a.vec r s) = if r+1 = d then ε • a.vec 0 (s+1) else a.vec (r+1) s := by
  let i : Fin d × Fin D := (⟨r,hr⟩,⟨s,hs⟩)
  have hl : a.link (a.vec r s) = if r+1 = d then a.vec 0 (s+1) else 0 :=
    a.link_at i
  have hx : a.X (a.vec r s) = a.vec (r+1) s := by
    simpa only [pow_one, pow_zero, mul_one, zero_add, Nat.add_comm 1] using a.translate 1 0 r s
  rw [turn, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hl, hx]
  split
  · next h => rw [a.outside (Or.inl h.ge), zero_add]
  · simp

theorem along (ε : ℂ) {r : ℕ} (hr : r < d) (s : ℕ) :
    (a.turn ε ^ r) (a.vec 0 s) = a.vec r s := by
  by_cases hs : s < D
  · induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih (by omega), a.step ε (by omega) hs,
        if_neg (by omega)]
  · have h := le_of_not_gt hs
    rw [a.outside (Or.inr h), map_zero, a.outside (Or.inr h)]

theorem wrap (ε : ℂ) {s : ℕ} (hs : s < D) :
    (a.turn ε ^ d) (a.vec 0 s) = ε • a.vec 0 (s+1) := by
  have hd := Nat.sub_add_cancel a.hd
  have he : a.turn ε ^ d = a.turn ε * a.turn ε ^ (d-1) := by rw [← pow_succ', hd]
  rw [he, ContinuousLinearMap.mul_apply, a.along ε (by omega), a.step ε (by omega) hs, if_pos hd]

theorem cycle (ε : ℂ) : a.turn ε ^ d = ε • a.Y := by
  suffices h : (a.turn ε ^ d).toLinearMap = (ε • a.Y).toLinearMap from
    ContinuousLinearMap.ext fun x => LinearMap.congr_fun h x
  apply a.basis.ext
  rintro ⟨r,s⟩
  rw [a.basis_at]
  change (a.turn ε ^ d) (a.vec r.val s.val) = ε • a.Y (a.vec r.val s.val)
  have hy : a.Y (a.vec r.val s.val) = a.vec r.val (s.val+1) := by
    simpa only [pow_zero, one_mul, pow_one, zero_add, Nat.add_comm 1] using
      a.translate 0 1 r.val s.val
  rw [hy, ← a.along ε r.isLt s.val, ← ContinuousLinearMap.mul_apply, ← pow_add,
    Nat.add_comm d, pow_add, ContinuousLinearMap.mul_apply, a.wrap ε s.isLt, map_smul,
    a.along ε r.isLt]

theorem rounds (ε : ℂ) (k : ℕ) (v : E) :
    (a.turn ε ^ (d*k)) v = ε^k • (a.Y^k) v := by
  rw [pow_mul, a.cycle]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ' a.Y, ContinuousLinearMap.mul_apply, ih,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, map_smul, smul_smul,
      pow_succ' ε]

theorem nil (ε : ℂ) : a.turn ε ^ (d*D) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [a.rounds, a.ynil, ContinuousLinearMap.zero_apply, smul_zero]

theorem orbit (ε : ℂ) {r : ℕ} (hr : r < d) (s : ℕ) :
    (a.turn ε ^ (r+d*s)) a.b = ε^s • a.vec r s := by
  have hv : (a.Y^s) a.b = a.vec 0 s := by rw [vec, pow_zero, one_mul]
  rw [pow_add, ContinuousLinearMap.mul_apply, a.rounds, hv, map_smul, a.along ε hr]

theorem long {ε : ℂ} (hε : ε ≠ 0) : (a.turn ε ^ (d*D-1)) a.b ≠ 0 := by
  have hd := a.hd
  have hD := a.hD
  have hm : d*D-1 = d-1+d*(D-1) := by
    have hl := Nat.mul_le_mul_left d hD
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  rw [hm, a.orbit ε (by omega)]
  exact smul_ne_zero (pow_ne_zero _ hε) a.corner

theorem close {τ : ℝ} (hτ : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℂ, ‖ε‖ ≤ η → ‖a.turn ε - a.X‖ < τ := by
  obtain ⟨η,hη,h⟩ := exists_pos_mul_lt hτ ‖a.link‖
  refine ⟨η,hη,fun ε hε => ?_⟩
  rw [turn, add_sub_cancel_left, norm_smul, mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hε (norm_nonneg _)) h

theorem generated {ε : ℂ} (hε : ε ≠ 0) :
    LinearMap.range (a.turn ε).toLinearMap ⊔ (ℂ ∙ a.b) = ⊤ := by
  let R := LinearMap.range (a.turn ε).toLinearMap
  have hs : span ℂ (Set.range a.grid) = ⊤ :=
    a.independent.span_eq_top_of_card_eq_finrank' (by simp [a.dim])
  apply top_unique
  rw [← hs]
  apply span_le.mpr
  rintro _ ⟨⟨r,s⟩,rfl⟩
  have mem : (a.turn ε ^ (r.val + d*s.val)) a.b ∈ R ⊔ (ℂ ∙ a.b) := by
    cases r.val + d*s.val with
    | zero => rw [pow_zero, ContinuousLinearMap.one_apply]; exact mem_sup_right (mem_span_singleton_self _)
    | succ j =>
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      exact mem_sup_left ⟨(a.turn ε ^ j) a.b, rfl⟩
  rw [a.orbit ε r.isLt] at mem
  have h := (R ⊔ (ℂ ∙ a.b)).smul_mem (ε^s.val)⁻¹ mem
  rw [inv_smul_smul₀ (pow_ne_zero _ hε)] at h
  exact h

theorem line {ε : ℂ} (hε : ε ≠ 0) {x y : E} (hx : x ≠ 0)
    (he : a.turn ε x = 0) (hy : a.turn ε y = 0) : ∃ c : ℂ, y = c • x := by
  classical
  let f := (a.turn ε).toLinearMap
  have dimker : finrank ℂ (LinearMap.ker f) ≤ 1 := by
    have h := (LinearMap.range f).finrank_sup_add_finrank_inf_eq (ℂ ∙ a.b)
    have h1 : finrank ℂ (ℂ ∙ a.b) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℂ) ({a.b} : Set E)
    have ht : LinearMap.range f ⊔ (ℂ ∙ a.b) = ⊤ := a.generated hε
    rw [ht, finrank_top] at h
    have h2 := f.finrank_range_add_finrank_ker
    omega
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp dimker
  obtain ⟨c,hc⟩ := hv ⟨x,he⟩
  obtain ⟨t,ht⟩ := hv ⟨y,hy⟩
  have cx : c • (v:E) = x := congrArg Subtype.val hc
  have ty : t • (v:E) = y := congrArg Subtype.val ht
  have hne : c ≠ 0 := by intro h; rw [h, zero_smul] at cx; exact hx cx.symm
  refine ⟨t * c⁻¹, ?_⟩
  rw [← cx, mul_smul, inv_smul_smul₀ hne, ty]

end Rect
#print axioms Rect.translate
#print axioms Rect.outside
#print axioms Rect.independent
#print axioms Rect.step
#print axioms Rect.along
#print axioms Rect.wrap
#print axioms Rect.cycle
#print axioms Rect.rounds
#print axioms Rect.nil
#print axioms Rect.orbit
#print axioms Rect.long
#print axioms Rect.close
#print axioms Rect.generated
#print axioms Rect.line
end JoinExtension
