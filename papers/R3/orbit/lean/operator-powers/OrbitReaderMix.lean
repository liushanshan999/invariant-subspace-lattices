import OrbitReaderBlocks

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy

theorem scaled_mix {p t C x y z : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) (hc : 0 < C)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (eq : z^p = t*x^p+y^p) :
    z / (C * (1+t)^(1/p)) = mix p t (x/C) (y/C) := by
  have pos := zero_lt_one.trans_le hp
  have h : 0 < 1+t := by positivity
  apply (Real.rpow_left_inj (by positivity)
    (mix_nonneg _ ht (by positivity) (by positivity)) pos.ne').mp
  rw [mix_power hp ht (by positivity) (by positivity),front,back,
    Real.div_rpow hz (by positivity),Real.mul_rpow hc.le (by positivity),
    Real.div_rpow hx hc.le,Real.div_rpow hy hc.le,one_div p,
    Real.rpow_inv_rpow h.le pos.ne',eq]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem mix_same {p t x : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    mix p t x x = x := by
  apply (Real.rpow_left_inj (mix_nonneg _ ht hx hx) hx (zero_lt_one.trans_le hp).ne').mp
  rw [mix_power hp ht hx hx,← add_mul,(weights ht).2.2,one_mul]

#print axioms scaled_mix
#print axioms mix_same
end OrbitClosed.Energy

namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy
open scoped ENNReal
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (p : Scale)

theorem pack_sub (n : ℕ) (u v x y : X n → ℂ) :
    d.pack n u v - d.pack n x y = d.pack n (u-x) (v-y) := by
  rw [pack,pack,pack,add_sub_add_comm,← map_sub,← map_sub,← smul_sub,← map_sub,
    sub_sub_sub_comm]

theorem packed_mix (h : d.Packed) (hp : p.val ≠ ∞) (n : ℕ) (u v : X n → ℂ) :
    size p (w.G (n+1) (d.pack n u v)) / (d.slots p hp).C (n+1) =
      mix p.val.toReal (d.t n ^ p.val.toReal)
        (size p (w.G n u) / (d.slots p hp).C n) (size p (w.G n v) / (d.slots p hp).C n) := by
  rw [h,(d.slots p hp).Cstep]
  exact scaled_mix (real_one_le p hp) (Real.rpow_nonneg (d.pos n).le _)
    ((d.slots p hp).Cpos n) (size_nonneg _ _) (size_nonneg _ _) (size_nonneg _ _)
    (d.paired_pow p hp n _ _)

theorem packed_max (h : d.Packed) (n : ℕ) (u v : X n → ℂ) :
    size supScale (w.G (n+1) (d.pack n u v)) ≤
      max (d.t n * size supScale (w.G n u)) (size supScale (w.G n v)) := by
  rw [h]
  exact d.paired_max n _ _

theorem packed_step (h : d.Packed) (n : ℕ) (v : X n → ℂ) :
    size p (w.G (n+1) (link (a.i n) (a.i (n+1)) v)) / d.factor p (n+1) ≤
      size p (w.G n v) / d.factor p n := by
  have eq : d.pack n v v = link (a.i n) (a.i (n+1)) v := by
    rw [pack,sub_self,map_zero,smul_zero,map_zero,add_zero]
  rw [← eq]
  by_cases hp : p.val = ∞
  · have e : p = supScale := Subtype.ext hp
    subst p
    rw [factor,factor,dif_pos hp,dif_pos hp,div_one,div_one]
    exact (d.packed_max h n v v).trans (max_le
      (mul_le_of_le_one_left (size_nonneg _ _) (d.cap _)) le_rfl)
  rw [factor,factor,dif_neg hp,dif_neg hp,d.packed_mix p h hp,
    mix_same (real_one_le p hp) (Real.rpow_nonneg (d.pos _).le _)
      (div_nonneg (size_nonneg _ _) ((d.slots p hp).Cpos _).le)]

#print axioms pack_sub
#print axioms packed_mix
#print axioms packed_max
#print axioms packed_step
#check @packed_mix
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
