import OrbitGauge
import OrbitCarryCopy

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open OrbitSeq OrbitInsert Module

variable {Y X Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Y] [DecidableEq Z]

def extendChart (H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)) (Z : Type) :
    (Y ⊕ Z → ℂ) ≃ₗ[ℂ] (Y ⊕ Z → ℂ) :=
  { paired H.toLinearMap LinearMap.id with
    invFun := paired H.symm.toLinearMap LinearMap.id
    left_inv := by
      intro x
      funext i
      cases i with
      | inl j => exact congrFun (H.symm_apply_apply (fun k => x (.inl k))) j
      | inr => rfl
    right_inv := by
      intro x
      funext i
      cases i with
      | inl j => exact congrFun (H.apply_symm_apply (fun k => x (.inl k))) j
      | inr => rfl }

structure Chart (H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)) (C : ℝ) : Prop where
  one : 1 ≤ C
  fwd : Good H.toLinearMap C
  rev : Good H.symm.toLinearMap C

variable {H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)} {C : ℝ}

theorem chart_exists (H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)) : ∃ C, Chart H C := by
  let A := H.toLinearMap.toContinuousLinearMap
  let B := H.symm.toLinearMap.toContinuousLinearMap
  refine ⟨max 1 (max (Fintype.card Y * ‖A‖) (Fintype.card Y * ‖B‖)),
    le_max_left _ _,?_,?_⟩
  · exact Bound.mono (old_price A le_rfl) (le_max_of_le_right (le_max_left _ _))
  exact Bound.mono (old_price B le_rfl) (le_max_of_le_right (le_max_right _ _))

theorem Chart.pad (h : Chart H C) (Z : Type) [Fintype Z] [DecidableEq Z] :
    Chart (extendChart H Z) C := by
  have hi : Good (LinearMap.id : Op Z) 1 := by
    constructor <;> intro i <;> simp [columns,apply_ite norm]
  exact ⟨h.one,Bound.mono (paired_good h.fwd hi) (max_le le_rfl h.one),
    Bound.mono (paired_good h.rev hi) (max_le le_rfl h.one)⟩

theorem Chart.forward (h : Chart H C) (p : Scale) (x : Y → ℂ) :
    size p (H x) ≤ C * size p x :=
  good_size p _ (zero_le_one.trans h.one) h.fwd x

theorem Chart.backward (h : Chart H C) (p : Scale) (x : Y → ℂ) :
    size p x ≤ C * size p (H x) := by
  have e : size p (H.symm (H x)) ≤ C * size p (H x) :=
    good_size p _ (zero_le_one.trans h.one) h.rev (H x)
  rwa [H.symm_apply_apply] at e

def Readers (F : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ)) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ k x, ‖F k x‖ ≤ L * ‖x‖

variable {F : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ)} {L : ℝ}

omit [DecidableEq Y] in
theorem readers_exist (F : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ)) : ∃ L, Readers F L := by
  refine ⟨∑ k, ‖(F k).toContinuousLinearMap‖,
    Finset.sum_nonneg (fun _ _ => norm_nonneg _),fun k x => ?_⟩
  exact ((F k).toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (fun j _ => norm_nonneg (F j).toContinuousLinearMap) (Finset.mem_univ k)) (norm_nonneg _))

omit [DecidableEq Y] in
theorem Readers.pad (h : Readers F L) (Z : Type) [Fintype Z] :
    Readers (fun k => (F k).comp (crop Y Z)) L := by
  refine ⟨h.1,fun k x => (h.2 k _).trans (mul_le_mul_of_nonneg_left ?_ h.1)⟩
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => norm_le_pi_norm x (.inl i)

omit [DecidableEq Y] in
theorem Readers.phys (h : Readers F L) (p : Scale) (k : Bool) (x y : Y → ℂ) :
    ‖F k x - F k y‖ ≤ L * size p (x-y) := by
  rw [← map_sub]
  exact (h.2 k _).trans (mul_le_mul_of_nonneg_left (sup_le_size p _) h.1)

theorem Readers.aux (h : Readers F L) (hc : Chart H C) (p : Scale) (k : Bool)
    (x y : Y → ℂ) : ‖F k x - F k y‖ ≤ L * C * size p (H (x-y)) := by
  rw [mul_assoc]
  exact (h.phys p k x y).trans (mul_le_mul_of_nonneg_left (hc.backward p _) h.1)

#print axioms chart_exists
#print axioms Chart.pad
#print axioms Chart.forward
#print axioms Chart.backward
#print axioms readers_exist
#print axioms Readers.pad
#print axioms Readers.phys
#print axioms Readers.aux
#check @Readers.aux
end OrbitRows.Splice.Geo.Carry
