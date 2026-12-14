import OrbitRefPower

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open OrbitRows Finset
variable {X Y Z : Type}

def perm (e : X ≃ Y) : (X → ℂ) ≃ₗ[ℂ] (Y → ℂ) where
  toFun v := fun y => v (e.symm y)
  invFun v := fun x => v (e x)
  left_inv v := funext fun x => congrArg v (e.symm_apply_apply x)
  right_inv v := funext fun y => congrArg v (e.apply_symm_apply y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diag (e : ((X ⊕ X) ⊕ Z) ≃ Y) (U V : Op X) (L : Op Z) : Op Y :=
  (perm e).conj (paired (paired U V) L)

def poly (s : Finset ℕ) (c : ℕ → ℂ) (U : Op X) : Op X := ∑ k ∈ s, c k • U^k

theorem perm_power (e : X ≃ Y) (U : Op X) (k : ℕ) :
    ((perm e).conj U)^k = (perm e).conj (U^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact ((perm e).conj_id).symm
  | succ k ih => rw [pow_succ,ih,pow_succ]; exact ((perm e).conj_comp U (U^k)).symm

theorem diag_poly (e : ((X ⊕ X) ⊕ Z) ≃ Y) (U V : Op X) (L : Op Z)
    (s : Finset ℕ) (c : ℕ → ℂ) :
    poly s c (diag e U V L) = diag e (poly s c U) (poly s c V) (poly s c L) := by
  simp only [diag,poly,perm_power,← map_smul,← map_sum,paired_poly]

theorem diag_sub (e : ((X ⊕ X) ⊕ Z) ≃ Y) (U V U' V' : Op X) (L L' : Op Z) :
    diag e U V L - diag e U' V' L' = diag e (U-U') (V-V') (L-L') := by
  rw [diag,diag,← map_sub,paired_sub,paired_sub]
  rfl

variable [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

theorem perm_good (e : X ≃ Y) {U : Op X} {a : ℝ} (h : Good U a) :
    Good ((perm e).conj U) a := by
  have col (y z : Y) : columns ((perm e).conj U) y z =
      columns U (e.symm y) (e.symm z) := by
    change U (fun x => if e x = y then 1 else 0) (e.symm z) = _
    simp only [columns,Equiv.apply_eq_iff_eq_symm_apply]
  constructor
  · intro y
    simp only [col]
    exact (e.symm.sum_comp fun x => ‖columns U (e.symm y) x‖).le.trans (h.1 _)
  intro z
  simp only [col]
  exact (e.symm.sum_comp fun x => ‖columns U x (e.symm z)‖).le.trans (h.2 _)

theorem diag_good (e : ((X ⊕ X) ⊕ Z) ≃ Y) {U V : Op X} {L : Op Z} {a : ℝ}
    (hu : Good U a) (hv : Good V a) (hl : Good L a) : Good (diag e U V L) a := by
  simpa only [max_self] using perm_good e (paired_good (paired_good hu hv) hl)

theorem zero_good {a : ℝ} (ha : 0 ≤ a) : Good (0 : Op X) a := by
  constructor <;> intro x <;> simpa [columns] using ha

theorem poly_good (s : Finset ℕ) (c : ℕ → ℂ) (L : Op Z) {a : ℝ}
    (h : ∀ k ∈ s, Good (L^k) 2) (hc : ∑ k ∈ s, ‖c k‖ ≤ a) :
    Good (poly s c L) (2*a) := by
  apply Bound.mono _ (mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 2 by norm_num))
  rw [mul_sum]
  apply Good.sum_bound
  intro k hk
  rw [mul_comm]
  exact Bound.scale (h k hk) (c k)

#print axioms perm_power
#print axioms diag_poly
#print axioms diag_sub
#print axioms perm_good
#print axioms diag_good
#print axioms zero_good
#print axioms poly_good
end OrbitSeq
