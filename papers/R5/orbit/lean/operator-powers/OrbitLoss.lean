import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Loss
open Finset
open Filter Topology

def w (p a C : ℝ) := a ^ (p - 1) / ((1 + a ^ p) * C)

theorem weight {p a C : ℝ} (ha : 0 < a) :
    w p a C = (a ^ p / (1 + a ^ p)) / (a * C) := by
  rw [w,Real.rpow_sub ha, Real.rpow_one]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem mean {p a U V Z : ℝ} (hp : 1 ≤ p) (ha : 0 < a)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hz : 0 ≤ Z) (blocks : a^p * U^p + V^p ≤ Z^p) :
    a^p / (1+a^p) * U + 1 / (1+a^p) * V ≤ Z / (1+a^p)^(1/p) := by
  have hpos : 0 < p := zero_lt_one.trans_le hp
  have ht : 0 < 1 + a ^ p := by positivity
  have h1 : a^p / (1 + a^p) + 1 / (1 + a^p) = 1 := by
    rw [← add_div,add_comm (a^p),div_self ht.ne']
  have hc := (convexOn_rpow hp).2 (show U ∈ Set.Ici (0:ℝ) from hu)
    (show V ∈ Set.Ici (0:ℝ) from hv) (by positivity) (by positivity) h1
  simp only [smul_eq_mul] at hc
  rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) hpos,
    Real.div_rpow hz (by positivity), one_div p, Real.rpow_inv_rpow ht.le hpos.ne']
  apply hc.trans
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul,← add_div]
  exact div_le_div_of_nonneg_right blocks ht.le

/-- The old distance `t` may be estimated separately from each endpoint.
`U,V` are the two uncorrected endpoint distances for a single candidate,
`Z` the new unnormalized norm. The two correction errors are paid separately
using `C'/C ≤ 2`, without requiring the corrected reads to be projections. -/
theorem lower {p a C t D U V Z X β : ℝ} (hp : 1 ≤ p) (ha : 0 < a) (cap : a ≤ 1)
    (hC : 0 < C) (hu : 0 ≤ U) (hv : 0 ≤ V) (hz : 0 ≤ Z) (hx : 0 ≤ X) (hb : 0 ≤ β)
    (blocks : a^p * U^p + V^p ≤ Z^p)
    (left : t ≤ U + D / a + β / 2 * (X + Z))
    (right : t ≤ V + β / 2 * (X + Z)) :
    t / C - (w p a C * D + β * X / (C * (1+a^p)^(1/p))) ≤
      (1 + β) * (Z / (C * (1+a^p)^(1/p))) := by
  let R := (1+a^p)^(1/p)
  let u := a^p / (1+a^p)
  let v := 1 / (1+a^p)
  have hpos := zero_lt_one.trans_le hp
  have hpow : 0 < 1 + a ^ p := by positivity
  have hr : 0 < R := by unfold R; positivity
  have hr2 : R ≤ 2 := by
    unfold R
    apply (Real.rpow_le_self_of_one_le (le_add_of_nonneg_right
      (Real.rpow_nonneg ha.le p)) ((div_le_one hpos).mpr hp)).trans
    linarith only [Real.rpow_le_one ha.le cap hpos.le]
  have hsum : u + v = 1 := by
    unfold u v
    rw [← add_div,add_comm (a^p),div_self hpow.ne']
  have hu0 : 0 ≤ u := by unfold u; positivity
  have hv0 : 0 ≤ v := by unfold v; positivity
  have ha1 := add_le_add (mul_le_mul_of_nonneg_left left hu0) (mul_le_mul_of_nonneg_left right hv0)
  have ha2 : t ≤ (u * U + v * V) + u * (D / a) + β / 2 * (X + Z) := by
    rw [← add_mul,hsum,one_mul] at ha1
    apply ha1.trans_eq
    calc
      _ = (u * U + v * V) + u * (D / a) + (u+v) * (β/2 * (X+Z)) := by ring
      _ = _ := by rw [hsum,one_mul]
  have hm : u * U + v * V ≤ Z / R := mean hp ha hu hv hz blocks
  have he : β / 2 * (X+Z) ≤ β * (X+Z) / R := by
    apply (le_div_iff₀ hr).mpr
    exact (mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ β / 2 * (X+Z))).trans_eq (by ring)
  have hmain := (div_le_div_of_nonneg_right
    (ha2.trans (add_le_add (add_le_add_right hm _) he)) hC.le)
  rw [weight ha]
  change t / C - (u / (a*C) * D + β * X / (C * R)) ≤ (1+β) * (Z / (C * R))
  rw [sub_le_iff_le_add]
  apply hmain.trans_eq
  ring

/-- Bernoulli at `a^p` gives an explicit coefficient `p-1`. In particular
there is no need to assume the weights have a positive lower bound. -/
theorem power {p q a C : ℝ} (pq : Real.HolderConjugate p q)
    (ha : 0 < a) (hC : 0 < C) :
    (w p a C) ^ q ≤ (p-1) * ((1/C)^q - (1/(C * (1 + a^p)^(1 / p)))^q) := by
  have h1 : 0 < 1 + a ^ p := by positivity
  have hh := one_add_mul_self_le_rpow_one_add
    (show -(1:ℝ) ≤ a ^ p by linarith only [Real.rpow_pos_of_pos ha p]) pq.symm.lt.le
  have hr : ((1 + a^p)^(1/p))^q = (1+a^p)^q / (1+a^p) := by
    rw [← Real.rpow_mul h1.le,one_div,inv_mul_eq_div, pq.symm.div_conj_eq_sub_one,
      Real.rpow_sub h1, Real.rpow_one]
  rw [w,Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul ha.le,
    pq.sub_one_mul_conj, Real.mul_rpow h1.le hC.le, Real.div_rpow (by norm_num) hC.le,
    Real.div_rpow (by norm_num) (by positivity), Real.mul_rpow hC.le (by positivity),hr,Real.one_rpow]
  have hc := Real.rpow_pos_of_pos hC q
  have hx := Real.rpow_pos_of_pos h1 q
  have hb := mul_le_mul_of_nonneg_left hh pq.sub_one_pos.le
  have hp := congrArg (fun t : ℝ => t * a ^ p) pq.sub_one_mul_conj
  dsimp at hp
  field_simp
  rw [mul_comm (C ^ q),div_le_div_iff_of_pos_right (mul_pos hx hc)]
  linarith only [hb, hp]

variable {p q : ℝ} {a C D : ℕ → ℝ}

theorem holder (pq : Real.HolderConjugate p q)
    (ha : ∀ n, 0 < a n) (hC : ∀ n, 0 < C n)
    (step : ∀ n, C (n+1) = C n * (1 + a n ^ p)^(1/p))
    (hD : ∀ n, 0 ≤ D n) (n m : ℕ) (h : n ≤ m) :
    ∑ j ∈ Ico n m, w p (a j) (C j) * D j ≤
      (p-1)^(1/q) * (∑ j ∈ Ico n m, D j ^ p)^(1/p) / C n := by
  have wp (j : ℕ) : 0 ≤ w p (a j) (C j) := by
    have := ha j
    have := hC j
    unfold w
    positivity
  have hs : ∑ j ∈ Ico n m, w p (a j) (C j) ^ q ≤ (p-1) * (1 / C n) ^ q := by
    let u := fun j => (1 / C j) ^ q
    calc
      _ ≤ ∑ j ∈ Ico n m, (p-1) * (u j - u (j+1)) := by
        refine sum_le_sum fun j _ => ?_
        unfold u
        rw [step]
        exact power pq (ha _) (hC _)
      _ = (p-1) * (u n - u m) := by
        rw [← mul_sum, ← neg_sub (u m) (u n), ← sum_Ico_sub u h, ← sum_neg_distrib]
        simp only [neg_sub]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg
        (one_div_nonneg.mpr (hC m).le) _)) pq.sub_one_pos.le
  refine (Real.inner_le_Lp_mul_Lq_of_nonneg (Ico n m) pq.symm
    (fun j _ => wp j) (fun j _ => hD j)).trans ?_
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (sum_nonneg fun j _ => Real.rpow_nonneg (wp j) _) hs pq.symm.one_div_nonneg)
    (Real.rpow_nonneg (sum_nonneg fun j _ => Real.rpow_nonneg (hD j) _) _)).trans ?_
  rw [Real.mul_rpow pq.sub_one_pos.le (Real.rpow_nonneg
    (one_div_nonneg.mpr (hC n).le) _), one_div q,
    Real.rpow_rpow_inv (one_div_nonneg.mpr (hC n).le) pq.symm.pos.ne']
  exact le_of_eq (by ring)

theorem endpoint (ha : ∀ n, 0 < a n) (hC : ∀ n, 0 < C n) (inc : Monotone C)
    (hD : ∀ n, 0 ≤ D n) (n m : ℕ) :
    ∑ j ∈ Ico n m, w 1 (a j) (C j) * D j ≤ (∑ j ∈ Ico n m, D j) / C n := by
  rw [Finset.sum_div]
  refine sum_le_sum fun j hj => ?_
  rw [w,sub_self,Real.rpow_zero,Real.rpow_one,div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_left (hD _) (hC _) ((inc (mem_Ico.mp hj).1).trans
    (le_mul_of_one_le_left (hC j).le (le_add_of_nonneg_right (ha j).le)))

theorem growth (hp : 1 ≤ p) (ha : ∀ n, 0 < a n) (hC : ∀ n, 0 < C n)
    (step : ∀ n, C (n+1) = C n * (1 + a n ^ p)^(1/p)) : Monotone C := by
  apply monotone_nat_of_le_succ
  intro n
  rw [step]
  exact le_mul_of_one_le_right (hC n).le (Real.one_le_rpow
    (le_add_of_nonneg_right (Real.rpow_nonneg (ha n).le p))
    (one_div_nonneg.mpr (zero_le_one.trans hp)))

def loss (p : ℝ) (a C b D : ℕ → ℝ) (X : ℝ) (m : ℕ) :=
  w p (a m) (C m) * D m + (b m - b (m+1)) * X / C (m+1)

variable {b : ℕ → ℝ} {X : ℝ}

theorem nonneg (p : ℝ) (ha : ∀ n, 0 < a n) (hC : ∀ n, 0 < C n)
    (dec : Antitone b) (hD : ∀ n, 0 ≤ D n) (hX : 0 ≤ X) (m : ℕ) :
    0 ≤ loss p a C b D X m := by
  have := ha m
  have := hC m
  have := hC (m+1)
  have := hD m
  have := sub_nonneg.mpr (dec (Nat.le_succ m))
  unfold loss w
  positivity

theorem correction (hC : ∀ n, 0 < C n) (inc : Monotone C) (dec : Antitone b)
    (hb : ∀ m, 0 ≤ b m) (hX : 0 ≤ X) (n m : ℕ) (h : n ≤ m) :
    ∑ j ∈ Ico n m, (b j - b (j+1)) * X / C (j+1) ≤ b n * X / C n := by
  calc
    _ ≤ ∑ j ∈ Ico n m, (b j - b (j+1)) * X / C n := by
      refine sum_le_sum fun j hj => div_le_div_of_nonneg_left
        (mul_nonneg (sub_nonneg.mpr (dec (Nat.le_succ j))) hX) (hC _) ?_
      exact inc ((mem_Ico.mp hj).1.trans (Nat.le_succ _))
    _ ≤ _ := by
      have he : ∑ j ∈ Ico n m, (b j - b (j+1)) = b n - b m := by
        rw [← neg_sub (b m) (b n), ← sum_Ico_sub b h, ← sum_neg_distrib]
        simp only [neg_sub]
      rw [← Finset.sum_div, ← Finset.sum_mul, he]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (sub_le_self _ (hb _)) hX) (hC n).le

def K (p : ℝ) := if p = 1 then 1 else (p-1)^(1 / Real.conjExponent p)

def tail (p : ℝ) (b D : ℕ → ℝ) (X : ℝ) (n : ℕ) :=
  K p * ((∑' j, D j ^ p) - ∑ j ∈ range n, D j ^ p) ^ (1/p) + b n * X

theorem vanish (hp : 1 ≤ p) (hb : Tendsto b atTop (𝓝 0))
    (hs : Summable fun j => D j ^ p) (X : ℝ) :
    Tendsto (tail p b D X) atTop (𝓝 0) := by
  have ht := tendsto_const_nhds (x := ∑' j, D j ^ p) |>.sub hs.hasSum.tendsto_sum_nat
  rw [sub_self] at ht
  have hpos := one_div_pos.mpr (zero_lt_one.trans_le hp)
  have hu := (ht.rpow_const (.inr hpos.le)).const_mul (K p)
  simpa only [Real.zero_rpow hpos.ne', mul_zero, zero_mul, add_zero] using hu.add (hb.mul_const X)

/-- The full tail estimate needed for the normalized separation argument.
The input `hs` is the summability of the disjoint physical difference blocks. -/
theorem cost (hp : 1 ≤ p) (ha : ∀ n, 0 < a n) (hC : ∀ n, 0 < C n)
    (step : ∀ n, C (n+1) = C n * (1 + a n ^ p)^(1/p))
    (dec : Antitone b) (hb : ∀ n, 0 ≤ b n) (hX : 0 ≤ X)
    (hD : ∀ n, 0 ≤ D n) (hs : Summable fun j => D j ^ p)
    (n m : ℕ) (h : n ≤ m) :
    ∑ j ∈ Ico n m, loss p a C b D X j ≤ tail p b D X n / C n := by
  have inc := growth hp ha hC step
  unfold loss tail
  rw [Finset.sum_add_distrib,add_div]
  refine add_le_add ?_ (correction hC inc dec hb hX n m h)
  have hlim : ∑ j ∈ Ico n m, D j ^ p ≤ (∑' j, D j ^ p) - ∑ j ∈ range n, D j ^ p := by
    rw [le_sub_iff_add_le',sum_range_add_sum_Ico _ h]
    exact hs.sum_le_tsum _ (fun j _ => Real.rpow_nonneg (hD j) _)
  rcases hp.eq_or_lt with rfl | hp
  · simp only [K,if_true,Real.rpow_one,div_one,one_mul] at hlim ⊢
    exact (endpoint ha hC inc hD n m).trans (div_le_div_of_nonneg_right hlim (hC n).le)
  rw [K, if_neg hp.ne']
  refine (holder (Real.HolderConjugate.conjExponent hp) ha hC step hD n m h).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sum_nonneg fun j _ => Real.rpow_nonneg (hD j) _) hlim
      (one_div_nonneg.mpr (zero_le_one.trans hp.le)))
    (Real.rpow_nonneg (sub_nonneg.mpr hp.le) _)) (hC n).le

#print axioms weight
#print axioms mean
#print axioms lower
#print axioms power
#print axioms holder
#print axioms endpoint
#print axioms growth
#print axioms nonneg
#print axioms correction
#print axioms vanish
#print axioms cost
end OrbitClosed.Loss
