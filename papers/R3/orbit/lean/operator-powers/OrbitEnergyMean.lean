import OrbitLoss

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy
open Finset

def front (t : ℝ) := t / (1+t)
def back (t : ℝ) := 1 / (1+t)
def mix (p t x y : ℝ) := (front t * x ^ p + back t * y ^ p) ^ (1/p)

variable {p t x y u v : ℝ}

theorem weights (ht : 0 ≤ t) : 0 ≤ front t ∧ 0 ≤ back t ∧ front t + back t = 1 := by
  unfold front back
  exact ⟨by positivity, by positivity, by rw [← add_div,add_comm t,div_self (by positivity)]⟩

theorem mix_nonneg (p : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ mix p t x y := by
  obtain ⟨h,k,_⟩ := weights ht
  unfold mix
  positivity

theorem mix_power (hp : 1 ≤ p) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mix p t x y ^ p = front t * x ^ p + back t * y ^ p := by
  obtain ⟨h,k,_⟩ := weights ht
  rw [mix,one_div,Real.rpow_inv_rpow (by positivity) (zero_lt_one.trans_le hp).ne']

theorem mix_mono (hp : 1 ≤ p) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ u) (k : y ≤ v) : mix p t x y ≤ mix p t u v := by
  obtain ⟨hl,hr,_⟩ := weights ht
  have hpos := zero_le_one.trans hp
  exact Real.rpow_le_rpow (by positivity : 0 ≤ front t * x ^ p + back t * y ^ p)
    (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h hpos) hl)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy k hpos) hr)) (one_div_nonneg.mpr hpos)

theorem mix_scale (hp : 1 ≤ p) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    {c : ℝ} (hc : 0 ≤ c) : mix p t (c*x) (c*y) = c * mix p t x y := by
  obtain ⟨h,k,_⟩ := weights ht
  unfold mix
  rw [Real.mul_rpow hc hx, Real.mul_rpow hc hy, mul_left_comm (front t),
    mul_left_comm (back t), ← mul_add, Real.mul_rpow (by positivity) (by positivity),
    one_div, Real.rpow_rpow_inv hc (zero_lt_one.trans_le hp).ne']

theorem mix_add (hp : 1 ≤ p) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    mix p t (x+u) (y+v) ≤ mix p t x y + mix p t u v := by
  obtain ⟨hl,hr,_⟩ := weights ht
  let pair := fun a b : ℝ => fun i : Bool =>
    if i then (front t) ^ p⁻¹ * a else (back t) ^ p⁻¹ * b
  have pos (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (i : Bool) : 0 ≤ pair a b i := by
    cases i <;> simp only [pair,Bool.false_eq_true,if_false,if_true] <;> positivity
  have norm (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (∑ i, pair a b i ^ p) ^ (1/p) = mix p t a b := by
    have h := (zero_lt_one.trans_le hp).ne'
    simp only [Fintype.sum_bool,pair,Bool.false_eq_true,if_false,if_true,
      Real.mul_rpow (Real.rpow_nonneg hl p⁻¹) ha,Real.mul_rpow (Real.rpow_nonneg hr p⁻¹) hb,
      Real.rpow_inv_rpow hl h,Real.rpow_inv_rpow hr h,mix]
  have add (i : Bool) : pair x y i + pair u v i = pair (x+u) (y+v) i := by
    cases i <;> simp [pair,mul_add]
  have h := Real.Lp_add_le_of_nonneg univ hp (fun i _ => pos x y hx hy i)
    (fun i _ => pos u v hu hv i)
  simp only [add,norm x y hx hy,norm u v hu hv,norm _ _ (add_nonneg hx hu) (add_nonneg hy hv)] at h
  exact h

theorem mix_sum {I : Type} (s : Finset I) (f g : I → ℝ) (hp : 1 ≤ p) (ht : 0 ≤ t)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    mix p t (∑ i ∈ s, f i) (∑ i ∈ s, g i) ≤ ∑ i ∈ s, mix p t (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : 0 < p := zero_lt_one.trans_le hp
    rw [sum_empty,sum_empty,sum_empty,mix,Real.zero_rpow h.ne',mul_zero,mul_zero,
      add_zero,Real.zero_rpow (one_div_pos.mpr h).ne']
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi]
    exact (mix_add hp ht (hf i) (hg i) (sum_nonneg fun j _ => hf j)
      (sum_nonneg fun j _ => hg j)).trans (add_le_add le_rfl ih)

/-- A short initial interval may be divided by the length of the full batch. -/
theorem sum_bound {I : Type} (s : Finset I) (f : I → ℝ) {L : ℕ} {C z : ℝ}
    (hp : 1 ≤ p) (hf : ∀ i ∈ s, 0 ≤ f i) (hl : 0 < L) (hc : 1 ≤ C)
    (hz : 0 ≤ z) (size : s.card ≤ L) (bound : ∑ i ∈ s, f i ^ p ≤ C * L * z ^ p) :
    ∑ i ∈ s, f i ≤ C * L * z := by
  have hL : (0:ℝ) < L := by exact_mod_cast hl
  have hC := zero_le_one.trans hc
  rw [← Real.rpow_le_rpow_iff (sum_nonneg hf) (by positivity) (zero_lt_one.trans_le hp)]
  refine (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s hp hf).trans ?_
  have h := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr size : (s.card : ℝ) ≤ L)
    (sub_nonneg.mpr hp)
  refine (mul_le_mul h bound
    (sum_nonneg fun i hi => Real.rpow_nonneg (hf i hi) _) (by positivity)).trans ?_
  rw [Real.mul_rpow (by positivity) hz,Real.mul_rpow hC hL.le,
    Real.rpow_sub hL,Real.rpow_one]
  calc
    _ = C * L ^ p * z ^ p := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hc hp) (by positivity))
      (by positivity)

#print axioms weights
#print axioms mix_nonneg
#print axioms mix_power
#print axioms mix_mono
#print axioms mix_scale
#print axioms mix_add
#print axioms mix_sum
#print axioms sum_bound
end OrbitClosed.Energy
