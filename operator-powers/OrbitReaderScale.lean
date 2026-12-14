import OrbitHeadSeparate
import OrbitEnergyTrace

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Slots
variable {P E : Type} [SemilatticeSup P] [OrderBot P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : Cuts P E} {w : Readout c} {p : ℝ} (s : Slots w p)

theorem one_le_C (n : ℕ) : 1 ≤ s.C n :=
  Loss.growth s.hp s.pos s.Cpos s.Cstep (Nat.zero_le n)

theorem C_le_pow (n : ℕ) : s.C n ≤ 2^n := by
  induction n with
  | zero => rw [pow_zero]; exact le_rfl
  | succ n ih =>
    have ht := zero_lt_one.trans_le s.hp
    have ha := (s.pos n).le
    have h : 1 + s.a n ^ p ≤ 2 := by
      linarith only [Real.rpow_le_one ha (s.cap n) ht.le]
    have hb := Real.rpow_le_self_of_one_le
      (le_add_of_nonneg_right (Real.rpow_nonneg ha p) : 1 ≤ 1 + s.a n ^ p)
      ((div_le_one ht).mpr s.hp)
    rw [s.Cstep,pow_succ]
    exact mul_le_mul ih (hb.trans h) (by positivity) (by positivity)

#print axioms one_le_C
#print axioms C_le_pow
end OrbitClosed.Slots

namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed
open scoped ENNReal
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (p : Scale)

theorem factor_bounds (n : ℕ) : 1 ≤ d.factor p n ∧ d.factor p n ≤ 2^n := by
  unfold factor
  split
  · exact ⟨le_rfl,one_le_pow₀ (by norm_num)⟩
  rename_i hp
  exact ⟨(d.slots p hp).one_le_C n,(d.slots p hp).C_le_pow n⟩

/-- Use the actual norm at the starting window, even when the exponent
has not been chosen at the time the polynomial data are fixed. -/
def lens (N : ℕ) (z : Space p) : Space p :=
  ((d.factor p N)⁻¹ : ℝ) • (w.readout p).G N z

theorem lens_dist (N : ℕ) (x y : Space p) :
    dist (d.lens p N x) (d.lens p N y) = ‖(w.readout p).G N (x-y)‖ / d.factor p N := by
  have hn := zero_le_one.trans (d.factor_bounds p N).1
  rw [lens,lens,dist_eq_norm,← smul_sub,← map_sub,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hn),div_eq_inv_mul]

theorem lens_sup (hp : p.val = ∞) (N : ℕ) :
    d.lens p N = (w.readout p).G N := by
  funext x
  rw [lens,factor,dif_pos hp,inv_one,one_smul]

theorem lens_lower (hp : p.val ≠ ∞) (N : ℕ) (x y : Space p)
    (_hx : (r.cuts p).p N x = x) (_hy : (r.cuts p).p N y = y) :
    ‖(w.readout p).G N (x-y)‖ / (d.slots p hp).C N ≤ 2 * dist (d.lens p N x) (d.lens p N y) := by
  rw [d.lens_dist,factor,dif_neg hp]
  exact le_mul_of_one_le_left (div_nonneg (norm_nonneg _) ((d.slots p hp).Cpos _).le)
    (by norm_num)

theorem lens_upper (hp : p.val ≠ ∞) (N : ℕ) (x y : Space p)
    (_hx : (r.cuts p).p N x = x) (_hy : (r.cuts p).p N y = y) :
    dist (d.lens p N x) (d.lens p N y) ≤ 2 * (‖(w.readout p).G N (x-y)‖ / (d.slots p hp).C N) := by
  rw [d.lens_dist,factor,dif_neg hp]
  exact le_mul_of_one_le_left (div_nonneg (norm_nonneg _) ((d.slots p hp).Cpos _).le)
    (by norm_num)

#print axioms factor_bounds
#print axioms lens_dist
#print axioms lens_sup
#print axioms lens_lower
#print axioms lens_upper
#check @lens_dist
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
