import JoinSlots

set_option autoImplicit false
noncomputable section
namespace JoinGlue
open JoinSlots Finset

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {n : ℕ}

/-- Repeat a map between possibly different spaces on the orthogonal slots. -/
def rep (n : ℕ) (f : E →L[ℂ] K) : Slots E n →L[ℂ] Slots K n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n+1) => K)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => f.comp (PiLp.proj 2 (fun _ : Fin (n+1) => E) j))

theorem rep_apply (f : E →L[ℂ] K) (x : Slots E n) (j : Fin (n+1)) :
    rep n f x j = f (x j) := rfl

theorem norm_rep (n : ℕ) (f : E →L[ℂ] K) : ‖rep n f‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [rep_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (f.le_opNorm (x j)) 2

variable {ι : Type} [Fintype ι] {F : ι → Type}
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
variable (inc : ∀ i, F i →L[ℂ] K) (proj : ∀ i, K →L[ℂ] F i)

/-- The old colour decomposition need not be orthogonal. -/
def glue (A : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n) : Slots K n →L[ℂ] Slots K n :=
  ∑ i, (rep n (inc i)).comp ((A i).comp (rep n (proj i)))

def factor : ℝ := ∑ i, ‖inc i‖ * ‖proj i‖

theorem factor_nonneg : 0 ≤ factor inc proj :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem glue_dist (A B : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n) {τ : ℝ}
    (h : ∀ i, ‖A i - B i‖ ≤ τ) :
    ‖glue inc proj A - glue inc proj B‖ ≤ factor inc proj * τ := by
  rw [glue, glue, ← sum_sub_distrib, factor, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp,
    mul_right_comm ‖inc i‖, mul_assoc]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  refine mul_le_mul (norm_rep _ _) ?_ (norm_nonneg _) (norm_nonneg _)
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  exact mul_le_mul (h i) (norm_rep _ _) (norm_nonneg _) ((norm_nonneg _).trans (h i))

theorem glue_apply (A : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n) (x : Slots K n) :
    glue inc proj A x = ∑ i, rep n (inc i) (A i (rep n (proj i) x)) := by
  simp only [glue, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]

theorem rep_sum (hsum : ∀ x, ∑ i, inc i (proj i x) = x) (x : Slots K n) :
    (∑ i, rep n (inc i) (rep n (proj i) x)) = x := by
  apply PiLp.ext
  intro j
  let ev := PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin (n+1) => K) j
  change ev (∑ i, rep n (inc i) (rep n (proj i) x)) = x j
  rw [map_sum]
  exact hsum (x j)

theorem glue_eq (hsum : ∀ x, ∑ i, inc i (proj i x) = x)
    (A : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n) (S : Slots K n →L[ℂ] Slots K n)
    (h : ∀ i x, rep n (inc i) (A i x) = S (rep n (inc i) x)) :
    glue inc proj A = S := by
  apply ContinuousLinearMap.ext
  intro x
  rw [glue_apply]
  simp only [h, ← map_sum, rep_sum inc proj hsum]

theorem glue_X (hsum : ∀ x, ∑ i, inc i (proj i x) = x)
    (T : ∀ i, F i →L[ℂ] F i) (S : K →L[ℂ] K) (h : ∀ i x, inc i (T i x) = S (inc i x))
    (n : ℕ) : glue inc proj (fun i => X n (T i)) = X n S := by
  refine glue_eq inc proj hsum _ _ fun i x => PiLp.ext fun j => ?_
  rw [rep_apply, x_apply, x_apply, rep_apply, h]

theorem glue_inc (hdiag : ∀ i x, proj i (inc i x) = x)
    (hoff : ∀ i j, i ≠ j → ∀ x, proj i (inc j x) = 0)
    (A : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n) (i : ι) (x : Slots (F i) n) :
    glue inc proj A (rep n (inc i) x) = rep n (inc i) (A i x) := by
  rw [glue_apply, sum_eq_single_of_mem i (mem_univ _)]
  · have he : rep n (proj i) (rep n (inc i) x) = x := PiLp.ext fun j => hdiag i (x j)
    rw [he]
  · intro j _ hji
    have he : rep n (proj j) (rep n (inc i) x) = 0 := PiLp.ext fun k => hoff j i hji (x k)
    rw [he, map_zero, map_zero]

theorem glue_pow_inc (hdiag : ∀ i x, proj i (inc i x) = x)
    (hoff : ∀ i j, i ≠ j → ∀ x, proj i (inc j x) = 0)
    (A : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n) (k : ℕ) (i : ι) (x : Slots (F i) n) :
    (glue inc proj A ^ k) (rep n (inc i) x) = rep n (inc i) ((A i ^ k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ' (A i), ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply, ih, glue_inc inc proj hdiag hoff]

theorem glue_pow (hsum : ∀ x, ∑ i, inc i (proj i x) = x)
    (hdiag : ∀ i x, proj i (inc i x) = x)
    (hoff : ∀ i j, i ≠ j → ∀ x, proj i (inc j x) = 0)
    (A : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n) (k : ℕ) :
    glue inc proj A ^ k = glue inc proj (fun i => A i ^ k) :=
  (glue_eq inc proj hsum _ _ fun i x => (glue_pow_inc inc proj hdiag hoff A k i x).symm).symm

theorem glue_poly (hsum : ∀ x, ∑ i, inc i (proj i x) = x)
    (hdiag : ∀ i x, proj i (inc i x) = x)
    (hoff : ∀ i j, i ≠ j → ∀ x, proj i (inc j x) = 0)
    (A : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n) (I : Finset ℕ) (c : ℕ → ℂ) :
    (∑ j ∈ I, c j • glue inc proj A ^ j) = glue inc proj (fun i => ∑ j ∈ I, c j • A i ^ j) := by
  symm
  refine glue_eq inc proj hsum _ _ fun i x => ?_
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum, map_smul,
    glue_pow_inc inc proj hdiag hoff]

#print axioms rep_apply
#print axioms norm_rep
#print axioms factor_nonneg
#print axioms glue_dist
#print axioms glue_apply
#print axioms rep_sum
#print axioms glue_eq
#print axioms glue_X
#print axioms glue_inc
#print axioms glue_pow_inc
#print axioms glue_pow
#print axioms glue_poly
end JoinGlue
