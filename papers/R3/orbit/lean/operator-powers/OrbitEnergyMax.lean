import OrbitEnergyFlow

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy

variable {E : ℕ → Type} {N L m : ℕ} {p t B : ℝ}

/-- Scalar Lipschitz step after the writing interval, allowing a new
coefficient at every step. Here u and v act on pairs of arguments. -/
theorem passive {X Y : Type} {g f : X → ℝ} {G F : Y → ℝ} {u v : Y → X}
    {K ε : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) (hg : ∀ x, 0 ≤ g x) (hf : ∀ x, 0 ≤ f x)
    (hG : ∀ y, 0 ≤ G y) (hk : 0 ≤ K) (ih : ∀ x, f x ≤ K * g x)
    (blocks : ∀ y, front t * g (u y)^p + back t * g (v y)^p ≤ G y ^ p)
    (step : ∀ y, F y ≤ mix p t (f (u y)) (f (v y)) + ε * G y) (y : Y) :
    F y ≤ (K+ε) * G y := by
  have h := mix_mono hp ht (hf _) (hf _) (ih (u y)) (ih (v y))
  rw [mix_scale hp ht (hg _) (hg _) hk] at h
  have hmix : mix p t (g (u y)) (g (v y)) ≤ G y := by
    rw [← Real.rpow_le_rpow_iff (mix_nonneg p ht (hg _) (hg _)) (hG y)
      (zero_lt_one.trans_le hp),mix_power hp ht (hg _) (hg _)]
    exact blocks y
  rw [add_mul]
  exact (step y).trans (add_le_add (h.trans (mul_le_mul_of_nonneg_left hmix hk)) le_rfl)

/-- In the maximum norm only the active block needs equal port weights.
On later steps the leading endpoint is multiplied by the true weight. -/
structure MaxFrame (E : ℕ → Type) (N L : ℕ) where
  length : 0 < L
  g : ∀ m, E m → ℝ
  u : ∀ m, E (m+1) → E m
  v : ∀ m, E (m+1) → E m
  a : ℕ → ℝ
  pos : ∀ m x, 0 ≤ g m x
  posA : ∀ j, 0 ≤ a j
  split : ∀ m, N ≤ m → ∀ x,
    max (a m * g m (u m x)) (g m (v m x)) ≤ g (m+1) x

namespace MaxFrame

variable (s : MaxFrame E N L) (f : ∀ m, E m → ℝ) (err : ℕ → ℝ)

theorem copy (hm : N ≤ m) (x : E (m+1)) {K : ℝ} (hk : 0 ≤ K)
    (ih : ∀ y, f m y ≤ K * s.g m y) :
    max (s.a m * f m (s.u m x)) (f m (s.v m x)) ≤ K * s.g (m+1) x := by
  obtain ⟨hu,hv⟩ := max_le_iff.mp (s.split m hm x)
  refine max_le ?_ ((ih _).trans (mul_le_mul_of_nonneg_left hv hk))
  refine (mul_le_mul_of_nonneg_left (ih _) (s.posA _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu hk

/-- An active read has size at most twice the new input distance.
No such bound on the unweighted front projection is needed later. -/
theorem uniform (hm : N ≤ m) (x : E m) (hb : 0 ≤ B) (dec : Antitone err)
    (cap : err N ≤ 1) (low : ∀ j, 0 ≤ err j) (base : ∀ y, f N y = 0)
    (read : ∀ j, E (j+1) → ℝ)
    (small : ∀ j, N ≤ j → j < N+L → ∀ y, read j y ≤ 2 * s.g (j+1) y)
    (step : ∀ j, N ≤ j → ∀ y,
      f (j+1) y ≤ max (s.a j * f j (s.u j y)) (f j (s.v j y)) +
        (if j < N+L then (2*B/L) * read j y else 0) +
        (err j - err (j+1)) * s.g (j+1) y) :
    f m x ≤ (4*B + 1) * s.g m x := by
  have len := s.length
  have hL : (0:ℝ) < L := by exact_mod_cast len
  let K := fun j => 4*B / L * (↑(min (j-N) L) : ℝ) + (err N - err j)
  have hk (j) (hj : N ≤ j) : 0 ≤ K j :=
    add_nonneg (by positivity) (sub_nonneg.mpr (dec hj))
  have bound : f m x ≤ K m * s.g m x := by
    induction m, hm using Nat.le_induction with
    | base => simp [base,K]
    | succ m h ih =>
      have hc := s.copy f h x (hk m h) ih
      refine (step m h x).trans ?_
      split
      · rename_i hi
        refine (add_le_add (add_le_add hc (mul_le_mul_of_nonneg_left (small m h hi x)
          (by positivity : 0 ≤ 2 * B / L))) le_rfl).trans_eq ?_
        unfold K
        rw [show min (m+1-N) L = min (m-N) L + 1 by omega,Nat.cast_add,Nat.cast_one]
        ring
      · rename_i hi
        rw [add_zero]
        refine (add_le_add hc le_rfl).trans_eq ?_
        unfold K
        rw [show min (m+1-N) L = min (m-N) L by omega]
        ring
  refine bound.trans (mul_le_mul_of_nonneg_right ?_ (s.pos m x))
  unfold K
  refine add_le_add ?_ ((sub_le_self _ (low _)).trans cap)
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right (m-N) L))
    (by positivity : 0 ≤ 4 * B / L)).trans_eq (div_mul_cancel₀ _ hL.ne')

end MaxFrame
#print axioms passive
#print axioms MaxFrame.copy
#print axioms MaxFrame.uniform
#check @MaxFrame.uniform
end OrbitClosed.Energy
