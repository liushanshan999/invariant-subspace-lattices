import OrbitSeqMatrix

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open OrbitRows
variable (p : Scale) {X Y : Type} [Fintype X] [Fintype Y] (i : X ↪ ℕ) (j : Y ↪ ℕ)

/-- Padding between two windows, expressed as a single finite matrix. -/
def link : (X → ℂ) →ₗ[ℂ] (Y → ℂ) :=
  ((read supScale j).comp (put supScale i)).toLinearMap

omit [Fintype Y] in
theorem read_link (v : X → ℂ) : read p j (put p i v) = link i j v := by
  funext k
  exact (coord_put p i v (j k)).trans (coord_put supScale i v (j k)).symm

theorem put_link (h : Set.range i ⊆ Set.range j) (v : X → ℂ) :
    put p j (link i j v) = put p i v := by
  rw [← read_link p]
  have e : cut p i (put p i v) = put p i v := by
    rw [cut,ContinuousLinearMap.comp_apply,read_put]
  simpa only [e] using (cut_nested p i j h (put p i v)).2

theorem link_size (h : Set.range i ⊆ Set.range j) (v : X → ℂ) :
    size p (link i j v) = size p v := by
  rw [← put_norm p j,put_link _ _ _ h,put_norm]

variable [DecidableEq X] (T : Op X) (U : Op Y)

theorem step_error (h : Set.range i ⊆ Set.range j) (k : ℕ)
    (A : Op X) {b : ℝ} (hb : 0 ≤ b)
    (bound : Bound (coeff ((U^k).comp (link i j) - (link i j).comp A)) b) (x : Space p) :
    dist ((lift p j U ^ k) (cut p i x)) (put p i (A (read p i x))) ≤ b * ‖x‖ := by
  let v := read p i x
  change dist ((lift p j U ^ k) (put p i v)) (put p i (A v)) ≤ _
  rw [← put_link p i j h v,← put_link p i j h (A v),power_put,dist_eq_norm,
    ← map_sub,put_norm]
  exact (schur p _ hb bound v).trans (mul_le_mul_of_nonneg_left (read_le p i x) hb)

theorem move (h : Set.range i ⊆ Set.range j) (k : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (bound : Bound (coeff ((U^k).comp (link i j) - (link i j).comp (T^k))) b) (x : Space p) :
    dist ((lift p j U ^ k) (cut p i x)) ((lift p i T ^ k) (cut p i x)) ≤ b * ‖x‖ := by
  rw [cut,ContinuousLinearMap.comp_apply,power_put]
  exact step_error p i j U h k _ hb bound x

#print axioms read_link
#print axioms put_link
#print axioms link_size
#print axioms step_error
#print axioms move
end OrbitSeq
