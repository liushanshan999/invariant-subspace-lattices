import JoinLayer

set_option autoImplicit false
noncomputable section
namespace JoinInitial
open JoinLayer JoinColourLift JoinSlots JoinCycle Module

abbrev Ambient (ι : Type) (m : ℕ) := PiLp 2 (fun _ : ι => Slots ℂ m)

def start (m : ℕ) : Slots ℂ m →L[ℂ] Slots ℂ m :=
  Y 0 (fun _ => 0) (1/8)

theorem start_nil (m : ℕ) : start m ^ (m+1) = 0 := by
  apply y_nil (d := 1)
  · exact zero_pow (by decide)
  · intro k hk h
    omega

theorem start_long (m : ℕ) : (start m ^ m) (first m 1) ≠ 0 := by
  intro h
  have eq := congrArg (fun x : Slots ℂ m => x (Fin.last m)) h
  change (Y (0 : ℂ →L[ℂ] ℂ) (fun _ => 0) (1/8) ^ m) (first m 1) (Fin.last m) = 0 at eq
  rw [leading (0 : ℂ →L[ℂ] ℂ) (fun _ => 0) (1/8) 1 m (Fin.last m) rfl] at eq
  exact smul_ne_zero (pow_ne_zero m (by norm_num : (1/8:ℂ) ≠ 0)) one_ne_zero eq

theorem start_bound (m : ℕ) : ‖start m‖ ≤ 1/8 := by
  apply (norm_y (0 : ℂ →L[ℂ] ℂ) (fun _ : Fin (m+1) => 0) (1/8) (by simp)).trans
  norm_num [norm_div]

variable (ι : Type) [Fintype ι] (m : ℕ)

def whole : Ambient ι m →L[ℂ] Ambient ι m :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => Slots ℂ m)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => (start m).comp (PiLp.proj 2 (fun _ : ι => Slots ℂ m) j))

theorem whole_bound : ‖whole ι m‖ ≤ 1/8 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((start m).le_opNorm (x i)).trans
    (mul_le_mul_of_nonneg_right (start_bound m) (norm_nonneg _))) 2

theorem initial (h : B ι < m+1) :
    ∃ p : Layer (fun _ : ι => Slots ℂ m) (Ambient ι m) (m+1), ‖p.S‖ ≤ 1/8 := by
  classical
  let inc (i : ι) : Slots ℂ m →L[ℂ] Ambient ι m :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => Slots ℂ m)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℂ (fun _ : ι => Slots ℂ m) i)
  let proj := PiLp.proj 2 (𝕜 := ℂ) (fun _ : ι => Slots ℂ m)
  have same (i : ι) (x : Slots ℂ m) : proj i (inc i x) = x := by
    change (Pi.single i x : ι → Slots ℂ m) i = x
    rw [Pi.single_eq_same]
  have diff (i j : ι) (hij : i ≠ j) (x : Slots ℂ m) : proj i (inc j x) = 0 := by
    change (Pi.single j x : ι → Slots ℂ m) i = 0
    rw [Pi.single_eq_of_ne hij]
  refine ⟨{
    inc := inc
    proj := proj
    iso := fun i x => PiLp.norm_toLp_single 2 (fun _ : ι => Slots ℂ m) i x
    total := ?_
    same := same
    diff := diff
    T := fun _ => start m
    S := whole ι m
    act := ?_
    strict := (whole_bound ι m).trans_lt (by norm_num)
    dim := fun _ => by simp
    large := h
    nil := fun _ => start_nil m
    b := fun _ => first m 1
    long := fun _ => start_long m
  },whole_bound ι m⟩
  · intro x
    apply PiLp.ext
    intro j
    change proj j (∑ i, inc i (proj i x)) = proj j x
    rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ _), same]
    exact fun i _ hij => diff j i hij.symm _
  · intro i x
    apply PiLp.ext
    intro j
    change proj j (inc i (start m x)) = start m (proj j (inc i x))
    by_cases hj : j = i
    · rw [hj,same,same]
    · rw [diff j i hj, diff j i hj, map_zero]

abbrev Colour := {i : JoinLimit.Diamond // i ≠ ⊥}

theorem diamond :
    ∃ p : Layer (fun _ : Colour => Slots ℂ 9) (Ambient Colour 9) 10, ‖p.S‖ ≤ 1/8 :=
  initial Colour 9 (by decide)

#print axioms start_nil
#print axioms start_long
#print axioms start_bound
#print axioms whole_bound
#print axioms initial
#print axioms diamond
end JoinInitial
