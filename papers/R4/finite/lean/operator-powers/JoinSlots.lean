import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace JoinSlots

abbrev Slots (E : Type) (n : ℕ) := PiLp 2 (fun _ : Fin (n+1) => E)

/-- Prescribed first and last entries; the extension uses n > 0. -/
def mask (n : ℕ) (l r : ℂ) (i : Fin (n+1)) := if i = 0 then l else if i = Fin.last n then r else 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {n d : ℕ}

private def blocks (f : Fin (n+1) → (Slots E n →L[ℂ] E)) :
    Slots E n →L[ℂ] Slots E n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n+1) => E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi f)

def diag (T : E →L[ℂ] E) (u : Fin (n+1) → ℂ) : Slots E n →L[ℂ] Slots E n :=
  blocks fun i => u i • (T.comp (PiLp.proj 2 (fun _ : Fin (n+1) => E) i))

def X (n : ℕ) (T : E →L[ℂ] E) : Slots E n →L[ℂ] Slots E n := diag T fun _ => 1

def shift (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :
    Slots E n →L[ℂ] Slots E n :=
  blocks (Fin.cases 0 fun i => PiLp.proj 2 (fun _ : Fin (n+1) => E) i.castSucc)

def Y (T : E →L[ℂ] E) (u : Fin (n+1) → ℂ) (τ : ℂ) : Slots E n →L[ℂ] Slots E n :=
  diag T u + τ • shift E n

def first (n : ℕ) (b : E) : Slots E n :=
  WithLp.toLp 2 (fun i : Fin (n+1) => if i = 0 then b else 0)

def last (n : ℕ) (b : E) : Slots E n :=
  WithLp.toLp 2 (fun i : Fin (n+1) => if i = Fin.last n then b else 0)

variable (T : E →L[ℂ] E) (u : Fin (n+1) → ℂ) (τ : ℂ)

theorem diag_apply (v : Slots E n) (i : Fin (n+1)) : diag T u v i = u i • T (v i) := rfl

theorem x_apply (v : Slots E n) (i : Fin (n+1)) : X n T v i = T (v i) := by
  rw [X, diag_apply, one_smul]

theorem shift_zero (v : Slots E n) : shift E n v 0 = 0 := rfl

theorem shift_succ (v : Slots E n) (i : Fin n) : shift E n v i.succ = v i.castSucc := by
  change (Fin.cases (motive := fun _ : Fin (n+1) => Slots E n →L[ℂ] E) 0
    (fun j => PiLp.proj 2 (fun _ : Fin (n+1) => E) j.castSucc) i.succ) v = _
  rw [Fin.cases_succ]
  rfl

theorem y_zero (v : Slots E n) : Y T u τ v 0 = u 0 • T (v 0) := by
  simp only [Y, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, PiLp.add_apply,
    PiLp.smul_apply, diag_apply, shift_zero, smul_zero, add_zero]

theorem y_succ (v : Slots E n) (i : Fin n) :
    Y T u τ v i.succ = u i.succ • T (v i.succ) + τ • v i.castSucc := by
  simp only [Y, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, PiLp.add_apply,
    PiLp.smul_apply, diag_apply, shift_succ]

theorem x_pow (v : Slots E n) (i : Fin (n+1)) (k : ℕ) :
    (X n T ^ k) v i = (T ^ k) (v i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ' T, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply, x_apply, ih]

theorem x_nil (n : ℕ) (T : E →L[ℂ] E) (hT : T ^ d = 0) : X n T ^ d = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  rw [x_pow, hT]
  rfl

theorem commute : Commute (X n T) (Y T u τ) := by
  show X n T * Y T u τ = Y T u τ * X n T
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, x_apply]
  cases i using Fin.cases with
  | zero => rw [y_zero, y_zero, x_apply, map_smul]
  | succ i => rw [y_succ, y_succ, x_apply, x_apply, map_add, map_smul, map_smul]

theorem first_pow (v : Slots E n) (k : ℕ) :
    (Y T u τ ^ k) v 0 = u 0 ^ k • (T ^ k) (v 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, y_zero, ih, map_smul, smul_smul,
      pow_succ' (u 0), pow_succ' T, ContinuousLinearMap.mul_apply]

theorem y_first (hT : T ^ d = 0) (v : Slots E n) : (Y T u τ ^ d) v 0 = 0 := by
  rw [first_pow, hT, ContinuousLinearMap.zero_apply, smul_zero]

omit [NormedSpace ℂ E] in
private theorem last_entry (b : E) (i : Fin (n+1)) :
    last n b i = if i = Fin.last n then b else 0 := rfl

theorem y_last_step (b : E) :
    Y T u τ (last n b) = last n (u (Fin.last n) • T b) := by
  apply PiLp.ext
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [y_zero, last_entry, last_entry]
    split
    · rename_i h
      rw [h]
    · rw [map_zero, smul_zero]
  | succ i =>
    have h : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
    rw [y_succ, last_entry, last_entry, last_entry, if_neg h, smul_zero, add_zero]
    split <;> simp_all

theorem last_pow (b : E) (k : ℕ) :
    (Y T u τ ^ k) (last n b) = last n (u (Fin.last n) ^ k • (T ^ k) b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih, y_last_step, map_smul, smul_smul,
      pow_succ' (u (Fin.last n)), pow_succ' T, ContinuousLinearMap.mul_apply]

theorem y_last (hT : T ^ d = 0) (b : E) : (Y T u τ ^ d) (last n b) = 0 := by
  rw [last_pow, hT, ContinuousLinearMap.zero_apply, smul_zero]
  apply PiLp.ext
  intro i
  simp [last_entry]

omit [NormedSpace ℂ E] in
private theorem first_entry (b : E) (i : Fin (n+1)) :
    first n b i = if i = 0 then b else 0 := rfl

theorem triangular (b : E) (k : ℕ) (i : Fin (n+1)) (h : k < i.val) :
    (Y T u τ ^ k) (first n b) i = 0 := by
  induction k generalizing i with
  | zero =>
    have hi : i ≠ 0 := by intro he; subst i; simp at h
    rw [pow_zero, ContinuousLinearMap.one_apply, first_entry, if_neg hi]
  | succ k ih =>
    cases i using Fin.cases with
    | zero => simp at h
    | succ i =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, y_succ, ih _ (by omega),
        ih i.castSucc (Nat.lt_of_succ_lt_succ h), map_zero, smul_zero, smul_zero, add_zero]

theorem leading (b : E) (k : ℕ) (i : Fin (n+1)) (h : k = i.val) :
    (Y T u τ ^ k) (first n b) i = τ ^ k • b := by
  induction k generalizing i with
  | zero =>
    have hi : i = 0 := Fin.ext h.symm
    rw [hi, pow_zero, ContinuousLinearMap.one_apply, first_entry, if_pos rfl, pow_zero, one_smul]
  | succ k ih =>
    cases i using Fin.cases with
    | zero => simp at h
    | succ i =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, y_succ, triangular T u τ b k i.succ
          (by omega), ih i.castSucc (Nat.succ.inj h), map_zero, smul_zero, zero_add, smul_smul,
        pow_succ']

theorem corner (b : E) (hτ : τ ≠ 0) (hb : (T^(d-1)) b ≠ 0) :
    (X n T ^ (d-1) * Y T u τ ^ n) (first n b) ≠ 0 := by
  intro h
  have eq := congrArg (fun v : Slots E n => v (Fin.last n)) h
  change (X n T ^ (d-1) * Y T u τ ^ n) (first n b) (Fin.last n) = 0 at eq
  rw [ContinuousLinearMap.mul_apply, x_pow, leading T u τ b n _ rfl, map_smul] at eq
  exact hb ((smul_eq_zero.mp eq).resolve_left (pow_ne_zero n hτ))

theorem norm_diag {M : ℝ} (hM : 0 ≤ M) (hu : ∀ i, ‖u i‖ ≤ M) :
    ‖diag T u‖ ≤ M * ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg _)) (fun v => ?_)
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [diag_apply, norm_smul, ← mul_pow, mul_assoc M]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hu i) (T.le_opNorm (v i))
    (norm_nonneg _) hM) 2

theorem norm_x (n : ℕ) (T : E →L[ℂ] E) : ‖X n T‖ ≤ ‖T‖ := by
  simpa only [X, one_mul] using norm_diag T (fun _ : Fin (n+1) => (1:ℂ))
    zero_le_one (fun _ => (norm_one : ‖(1:ℂ)‖ = 1).le)

theorem norm_shift (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :
    ‖shift E n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => ‖v i‖ ^ 2)]
  simp only [shift_zero, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add, shift_succ]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem norm_y (hu : ∀ i, ‖u i‖ ≤ 1) : ‖Y T u τ‖ ≤ ‖T‖ + ‖τ‖ := by
  apply (norm_add_le _ _).trans
  apply add_le_add
  · simpa only [one_mul] using norm_diag T u zero_le_one hu
  · rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_shift E n)

def ends (u : Fin (n+1) → ℂ) (i : Fin (n+1)) : ℂ :=
  if i = 0 ∨ i = Fin.last n then u i else 0

theorem norm_y_sub (hT : ‖T‖ ≤ 1)
    (hu : ∀ i, i ≠ 0 → i ≠ Fin.last n → ‖u i‖ ≤ ‖τ‖) :
    ‖Y T u τ - diag T (ends u)‖ ≤ 2 * ‖τ‖ := by
  have h : Y T u τ - diag T (ends u) = diag T (u - ends u) + τ • shift E n := by
    unfold Y
    rw [add_sub_right_comm]
    congr 1
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    rw [ContinuousLinearMap.sub_apply, PiLp.sub_apply, diag_apply, diag_apply, diag_apply,
      Pi.sub_apply, sub_smul]
  have bound : ∀ i, ‖(u - ends u) i‖ ≤ ‖τ‖ := by
    intro i
    rw [Pi.sub_apply, ends]
    split
    · rw [sub_self, norm_zero]
      exact norm_nonneg _
    · rename_i hi
      rw [sub_zero]
      exact hu i (fun h0 => hi (Or.inl h0)) (fun h1 => hi (Or.inr h1))
  rw [h, two_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (norm_diag T _ (norm_nonneg _) bound).trans (mul_le_of_le_one_right (norm_nonneg _) hT)
  · rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_shift E n)

#print axioms diag_apply
#print axioms x_apply
#print axioms shift_zero
#print axioms shift_succ
#print axioms y_zero
#print axioms y_succ
#print axioms x_pow
#print axioms x_nil
#print axioms commute
#print axioms first_pow
#print axioms y_first
#print axioms y_last_step
#print axioms last_pow
#print axioms y_last
#print axioms triangular
#print axioms leading
#print axioms corner
#print axioms norm_diag
#print axioms norm_x
#print axioms norm_shift
#print axioms norm_y
#print axioms norm_y_sub
end JoinSlots
