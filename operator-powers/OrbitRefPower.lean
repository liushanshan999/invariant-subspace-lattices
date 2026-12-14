import OrbitReference

set_option autoImplicit false
noncomputable section
namespace OrbitRows
open Finset Module
variable {X Z : Type}

/-- The two independent diagonal blocks, in physical coordinates. -/
def paired (T : Op X) (L : Op Z) : Op (X ⊕ Z) where
  toFun x := Sum.elim (T (fun a => x (.inl a))) (L (fun a => x (.inr a)))
  map_add' x y := by
    have split (f : X → X ⊕ Z) : (fun a => (x+y) (f a)) =
        (fun a => x (f a)) + (fun a => y (f a)) := rfl
    have split' (f : Z → X ⊕ Z) : (fun a => (x+y) (f a)) =
        (fun a => x (f a)) + (fun a => y (f a)) := rfl
    rw [split Sum.inl, split' Sum.inr, map_add, map_add]
    funext i
    cases i <;> rfl
  map_smul' c x := by
    have split (f : X → X ⊕ Z) : (fun a => (c • x) (f a)) = c • (fun a => x (f a)) := rfl
    have split' (f : Z → X ⊕ Z) : (fun a => (c • x) (f a)) = c • (fun a => x (f a)) := rfl
    rw [split Sum.inl, split' Sum.inr, map_smul, map_smul]
    funext i
    cases i <;> rfl

theorem paired_power (T : Op X) (L : Op Z) (k : ℕ) :
    paired T L ^ k = paired (T^k) (L^k) := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero,pow_zero]
    apply LinearMap.ext
    intro x
    funext i
    cases i <;> rfl
  | succ k ih =>
    rw [pow_succ,ih,pow_succ,pow_succ]
    apply LinearMap.ext
    intro x
    funext i
    cases i <;> rfl

theorem paired_poly (T : Op X) (L : Op Z) (s : Finset ℕ) (a : ℕ → ℂ) :
    (∑ j ∈ s, a j • paired T L ^ j) =
      paired (∑ j ∈ s, a j • T ^ j) (∑ j ∈ s, a j • L ^ j) := by
  simp only [paired_power]
  apply LinearMap.ext
  intro x
  funext i
  cases i <;> simp only [paired,LinearMap.coe_mk,AddHom.coe_mk,Sum.elim_inl,
    Sum.elim_inr,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply]

theorem paired_sub (T V : Op X) (L W : Op Z) :
    paired T L - paired V W = paired (T-V) (L-W) := by
  apply LinearMap.ext
  intro x
  funext i
  cases i <;> rfl

variable [DecidableEq X] [DecidableEq Z]

theorem paired_left (T : Op X) (L : Op Z) (x : X) :
    paired T L (unitCol (.inl x)) = includeOld X Z (T (unitCol x)) := by
  have h : (fun z : Z => unitCol (Sum.inl x : X ⊕ Z) (.inr z)) = 0 := by
    funext z; simp [unitCol]
  have k : (fun y : X => unitCol (Sum.inl x : X ⊕ Z) (.inl y)) = unitCol x := by
    funext y; simp [unitCol]
  change Sum.elim (T _) (L _) = _
  rw [h,k,map_zero]
  rfl

theorem paired_right (T : Op X) (L : Op Z) (z : Z) :
    paired T L (unitCol (.inr z)) = Sum.elim (fun _ => 0) (L (unitCol z)) := by
  have h : (fun x : X => unitCol (Sum.inr z : X ⊕ Z) (.inl x)) = 0 := by
    funext x; simp [unitCol]
  have k : (fun y : Z => unitCol (Sum.inr z : X ⊕ Z) (.inr y)) = unitCol z := by
    funext y; simp [unitCol]
  change Sum.elim (T _) (L _) = _
  rw [h,k,map_zero]
  rfl

variable [Fintype X] [Fintype Z]

/-- In both row and column norms disjoint diagonal blocks cost the
maximum. A sum here would grow after repeatedly copying the old block. -/
theorem paired_good {T : Op X} {L : Op Z} {M N : ℝ} (ht : Good T M) (hl : Good L N) :
    Good (paired T L) (max M N) := by
  change Bound (fun i => paired T L (unitCol i)) _
  constructor
  · rintro (x|z)
    · simp only [paired_left,Fintype.sum_sum_type]
      simpa [includeOld] using (ht.1 x).trans (le_max_left M N)
    · simp only [paired_right,Fintype.sum_sum_type]
      simpa using (hl.1 z).trans (le_max_right M N)
  rintro (x|z)
  · rw [Fintype.sum_sum_type]
    simp only [paired_left,paired_right,Sum.elim_inl,norm_zero,sum_const_zero,add_zero]
    exact (ht.2 x).trans (le_max_left M N)
  · rw [Fintype.sum_sum_type]
    simp only [paired_left,paired_right,Sum.elim_inr,includeOld,LinearMap.coe_mk,
      AddHom.coe_mk,norm_zero,sum_const_zero,zero_add]
    exact (hl.2 z).trans (le_max_right M N)

omit [DecidableEq X] [Fintype X] in
/-- An arbitrary finite support is allowed, in particular the sparse
exponent set produced by the interpolation step. -/
theorem sparse_good {L : Op Z} {r C : ℝ} (hl : Good L r) (s : Finset ℕ) (a : ℕ → ℂ)
    (h : ∀ j ∈ s, r^j ≤ C) :
    Good (∑ j ∈ s, a j • L^j) (C * ∑ j ∈ s, ‖a j‖) := by
  rw [mul_sum]
  apply Good.sum_bound
  intro i hi
  rw [mul_comm]
  exact Bound.scale (Bound.mono (hl.power i) (h i hi)) (a i)

/-- On subtracting the zero extension of any prescribed operator,
there are only two terms: the old approximation error and the new
polynomial evaluated on a bounded weighted shift. -/
theorem paired_estimate {T V : Op X} {L : Op Z} {r M : ℝ} (hl : Good L r)
    (s : Finset ℕ) (a : ℕ → ℂ) (h : ∀ j ∈ s, r^j ≤ 2)
    (ht : Good ((∑ j ∈ s, a j • T^j) - V) M) :
    Good ((∑ j ∈ s, a j • paired T L ^ j) - paired V (0 : Op Z))
      (max M (2 * ∑ j ∈ s, ‖a j‖)) := by
  rw [paired_poly,paired_sub,sub_zero]
  exact paired_good ht (sparse_good hl s a h)

#print axioms paired_power
#print axioms paired_poly
#print axioms paired_sub
#print axioms paired_left
#print axioms paired_right
#print axioms paired_good
#print axioms sparse_good
#print axioms paired_estimate
end OrbitRows
