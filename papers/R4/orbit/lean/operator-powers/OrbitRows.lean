import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace OrbitRows
open Finset

/- Matrices are indexed by the column first. A bound is required in BOTH
directions; in particular a bound on individual column vectors does not
control the terminal return. -/
variable {I J X : Type*} [Fintype I] [Fintype J] [Fintype X]

def Bound (H : I → X → ℂ) (b : ℝ) : Prop :=
  (∀ i, ∑ x, ‖H i x‖ ≤ b) ∧ (∀ x, ∑ i, ‖H i x‖ ≤ b)

namespace Bound
variable {H K : I → X → ℂ} {a b : ℝ}

theorem mono (h : Bound H a) (hab : a ≤ b) : Bound H b :=
  ⟨fun i => (h.1 i).trans hab, fun x => (h.2 x).trans hab⟩

theorem add (h : Bound H a) (k : Bound K b) : Bound (H+K) (a+b) := by
  constructor
  · intro i
    apply le_trans _ (add_le_add (h.1 i) (k.1 i))
    rw [← sum_add_distrib]
    exact sum_le_sum fun x _ => norm_add_le _ _
  intro x
  apply le_trans _ (add_le_add (h.2 x) (k.2 x))
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => norm_add_le _ _

theorem scale (h : Bound H a) (z : ℂ) : Bound (z • H) (‖z‖*a) := by
  constructor
  · intro i
    simpa only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_sum] using
      mul_le_mul_of_nonneg_left (h.1 i) (norm_nonneg z)
  intro x
  simpa only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_sum] using
    mul_le_mul_of_nonneg_left (h.2 x) (norm_nonneg z)

theorem restrict (h : Bound H a) (f : J ↪ I) : Bound (H ∘ f) a := by
  classical
  refine ⟨fun j => h.1 (f j), fun x => ?_⟩
  have hu : (∑ i ∈ univ.image f, ‖H i x‖) ≤ ∑ i, ‖H i x‖ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)
  rw [sum_image f.injective.injOn] at hu
  exact hu.trans (h.2 x)

theorem atoms [DecidableEq X] (f : I ↪ X) (w : I → ℂ) (ha : 0 ≤ a)
    (hw : ∀ i, ‖w i‖ ≤ a) :
    Bound (fun i x => if x = f i then w i else 0) a := by
  constructor
  · intro i
    simpa [apply_ite norm] using hw i
  intro x
  by_cases he : ∃ i, x = f i
  · obtain ⟨i, rfl⟩ := he
    rw [sum_eq_single i]
    · simpa using hw i
    · intro j _ hji
      simp [show f i ≠ f j from fun heq => hji (f.injective heq).symm]
    · simp
  push_neg at he
  simpa [he] using ha

end Bound

/-- The left summand comprises all the heads in all colours. The right
summand comprises the first gap column of each colour. -/
def pad (J : Type*) (H : I → X → ℂ) : I ⊕ J → X → ℂ := Sum.elim H (fun _ => 0)

theorem pad_bound {H : I → X → ℂ} {a : ℝ} (ha : 0 ≤ a) (h : Bound H a) :
    Bound (pad J H) a := by
  constructor
  · rintro (i|j)
    · exact h.1 i
    simpa [pad] using ha
  intro x
  simpa [pad, Fintype.sum_sum_type] using h.2 x

def affine (A B : ℂ) (s : I ↪ I ⊕ J) (H : I ⊕ J → X → ℂ) : I → X → ℂ :=
  A • (H ∘ Sum.inl) + B • (H ∘ s)

theorem affine_bound {H : I ⊕ J → X → ℂ} {a : ℝ} (ha : 0 ≤ a) (h : Bound H a)
    {A B : ℂ} (hab : ‖A‖ + ‖B‖ ≤ 2) (s : I ↪ I ⊕ J) :
    Bound (affine A B s H) (2*a) := by
  let f : I ↪ I ⊕ J := ⟨Sum.inl, Sum.inl_injective⟩
  refine (((h.restrict f).scale A).add ((h.restrict s).scale B)).mono ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hab ha

/-- The actual row recursion (8), with `F` supported on fresh coordinates.
`F 0` is used in the first positive row. -/
def heads (A B : ℂ) (s : I ↪ I ⊕ J) (H : I ⊕ J → X → ℂ)
    (F : ℕ → I ⊕ J → X → ℂ) : ℕ → I ⊕ J → X → ℂ
  | 0 => H
  | n+1 => pad J (affine A B s (heads A B s H F n)) + F n

theorem heads_bound {A B : ℂ} (hab : ‖A‖ + ‖B‖ ≤ 2) (s : I ↪ I ⊕ J)
    {H : I ⊕ J → X → ℂ} {F : ℕ → I ⊕ J → X → ℂ} {C g : ℝ}
    (hc : 0 ≤ C) (hg : 0 < g) (h : Bound H C) (n : ℕ)
    (fresh : ∀ k < n, Bound (F k) (g * 4^k)) :
    Bound (heads A B s H F n) (2^n*C + (g/2)*4^n) := by
  induction n with
  | zero => exact h.mono (by norm_num; linarith)
  | succ n ih =>
    have h' := ih (fun k hk => fresh k (by omega))
    have u := affine_bound (by positivity) h' hab s
    refine ((pad_bound (by positivity) u).add (fresh n (by omega))).mono ?_
    rw [pow_succ, pow_succ]
    linarith

/-- Fixing the arbitrarily small head weight first still permits a
positive terminal row with the required geometric domination. -/
theorem choose_rows (C : ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ n : ℕ, 2^(n+1)*C ≤ g*4^n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2*C/g) (show (1 : ℝ) < 2 by norm_num)
  have hl := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hg).mp hn).le
    (show (0 : ℝ) ≤ 2^n by positivity)
  refine ⟨n, ?_⟩
  rw [pow_succ, show (4:ℝ) = 2*2 by norm_num, mul_pow]
  linarith only [hl]

theorem terminal_bound {A B : ℂ} (hab : ‖A‖ + ‖B‖ ≤ 2) (s : I ↪ I ⊕ J)
    {H : I ⊕ J → X → ℂ} {F : ℕ → I ⊕ J → X → ℂ} {C g : ℝ}
    (hc : 0 ≤ C) (hg : 0 < g) (h : Bound H C) (n : ℕ)
    (wide : 2^(n+1)*C ≤ g*4^n)
    (fresh : ∀ k < n+1, Bound (F k) (g * 4^k)) :
    Bound ((-(↑(g*4^n : ℝ) : ℂ))⁻¹ •
      affine A B s (heads A B s H F (n+1))) 6 := by
  have hb := heads_bound hab s hc hg h (n+1) fresh
  have hb' := hb.mono (show 2^(n+1)*C + (g/2)*4^(n+1) ≤ 3*(g*4^n) by
    rw [pow_succ (4 : ℝ)]
    linarith only [wide])
  refine ((affine_bound (by positivity) hb' hab s).scale _).mono ?_
  have hp : 0 < g*4^n := by positivity
  rw [norm_inv, norm_neg, Complex.norm_real, Real.norm_of_nonneg hp.le,
    inv_mul_le_iff₀ hp]
  linarith

section Chain
variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable (Y : Module.End ℂ E) (e : E) (c : ℕ)

/-- Consecutive rows in one orbit, before changing to the fresh coordinates. -/
def row (j i : ℕ) : E := (Y ^ (j*c+i)) e

theorem step (j i : ℕ) : Y (row Y e c j i) = row Y e c j (i+1) := by
  unfold row
  rw [← Nat.add_assoc, pow_succ']
  rfl

theorem across (j i : ℕ) : (Y ^ c) (row Y e c j i) = row Y e c (j+1) i := by
  unfold row
  rw [show (j+1)*c+i = c+(j*c+i) by rw [Nat.succ_mul]; omega,
    pow_add Y c, Module.End.mul_apply]

theorem beyond {m : ℕ} (stop : (Y ^ (m*c)) e = 0) (i : ℕ) :
    row Y e c m i = 0 := by
  rw [row, add_comm, pow_add, Module.End.mul_apply, stop, map_zero]

/-- This is `g_(j+1) φ_(j+1,i)` on the new heads. The same expression
at the first gap column measures exactly the one-step boundary error. -/
def defect (A B : ℂ) (j i : ℕ) : E :=
  row Y e c (j+1) i - (A • row Y e c j i + B • row Y e c j (i+1))

theorem defect_step (A B : ℂ) (j i : ℕ) :
    Y (defect Y e c A B j i) = defect Y e c A B j (i+1) := by
  simp only [defect, map_sub, map_add, map_smul, step]

theorem defect_across (A B : ℂ) (j i : ℕ) :
    (Y ^ c) (defect Y e c A B j i) = defect Y e c A B (j+1) i := by
  simp only [defect, map_sub, map_add, map_smul, across]

theorem head_across {A B t : ℂ} {j i : ℕ} {v w : E}
    (ht : t ≠ 0) (h : defect Y e c A B j i = t • v)
    (k : defect Y e c A B (j+1) i = (t * 4) • w) :
    (Y ^ c) v = (4:ℂ) • w := by
  have h' := defect_across Y e c A B j i
  rw [h, k, map_smul, mul_smul] at h'
  exact smul_right_injective E ht h'

theorem last_across {A B t : ℂ} {j i : ℕ} {v : E}
    (ht : t ≠ 0) (h : defect Y e c A B j i = t • v)
    (stop : (Y ^ ((j+2)*c)) e = 0) :
    (Y ^ c) v =
      (-t)⁻¹ • (A • row Y e c (j+1) i + B • row Y e c (j+1) (i+1)) := by
  have h' := defect_across Y e c A B j i
  rw [h, map_smul, defect, beyond Y e c stop, zero_sub] at h'
  rw [← neg_eq_iff_eq_neg.mpr h', ← neg_smul, inv_smul_smul₀ (neg_ne_zero.mpr ht)]

end Chain

/-- Terminal columns of an actual chain in a coordinate space. The only
input on positive rows is the local recursion (8) and the gap bound.
`s` advances the head column by one, staying in its colour and landing
in the extra gap column at the right end. The injections `f k` need
only be injective within each row for this part of the estimate. -/
theorem last_matrix [DecidableEq X] (Y : Module.End ℂ (X → ℂ)) (c : ℕ)
    (e : J → X → ℂ) (colour : I ⊕ J → J) (col : I ⊕ J → ℕ) (s : I ↪ I ⊕ J)
    (same : ∀ i, colour (s i) = colour (.inl i))
    (next : ∀ i, col (s i) = col (.inl i)+1)
    {A B : ℂ} (hab : ‖A‖ + ‖B‖ ≤ 2) {C g : ℝ} (hc : 0 ≤ C) (hg : 0 < g)
    (n : ℕ) (wide : 2^(n+1)*C ≤ g*4^n)
    (initial : Bound (fun r => row Y (e (colour r)) c 0 (col r)) C)
    (f : ℕ → (I ⊕ J ↪ X)) (w : ℕ → J → ℂ)
    (head : ∀ k ≤ n, ∀ i, defect Y (e (colour (.inl i))) c A B k (col (.inl i)) =
      (↑(g*4^k : ℝ) : ℂ) • (fun x => if x = f k (.inl i) then (1:ℂ) else 0))
    (gap : ∀ k ≤ n, ∀ j, row Y (e (colour (.inr j))) c (k+1) (col (.inr j)) =
      (fun x => if x = f k (.inr j) then w k j else 0))
    (gap_small : ∀ k ≤ n, ∀ j, ‖w k j‖ ≤ g*4^k)
    (stop : ∀ j, (Y ^ ((n+2)*c)) (e j) = 0) :
    Bound (fun i : I => (Y ^ c) (fun x => if x = f n (.inl i) then (1:ℂ) else 0)) 6 := by
  let H (k : ℕ) (r : I ⊕ J) := row Y (e (colour r)) c k (col r)
  let v (k : ℕ) : I ⊕ J → ℂ := Sum.elim (fun _ => (↑(g*4^k : ℝ) : ℂ)) (w k)
  let F (k : ℕ) (r : I ⊕ J) (x : X) := if x = f k r then v k r else 0
  have fresh (k : ℕ) (hk : k < n+1) : Bound (F k) (g*4^k) := by
    apply Bound.atoms (f k) (v k) (by positivity)
    rintro (i|j)
    · simp [v, Complex.norm_real, abs_of_pos hg]
    exact gap_small k (by omega) j
  have recurs (m : ℕ) (hm : m ≤ n+1) : heads A B s (H 0) F m = H m := by
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [heads, ih (by omega)]
      funext r
      cases r with
      | inl i =>
        have hu := head k (by omega) i
        rw [defect, sub_eq_iff_eq_add, add_comm ((↑(g*4^k : ℝ) : ℂ) • _)] at hu
        simp only [Pi.add_apply, pad, Sum.elim_inl, affine, Pi.smul_apply, Function.comp_apply,
          H, same, next, hu]
        congr 1
        funext x
        by_cases hx : x = f k (.inl i) <;> simp [F, v, hx]
      | inr j =>
        simp [pad, H, gap k (by omega) j, F, v]
  have hb := terminal_bound hab s hc hg (H := H 0) initial n wide fresh
  rw [recurs (n+1) le_rfl] at hb
  convert hb using 1
  funext i
  simp only [Pi.smul_apply, affine, Pi.add_apply, Function.comp_apply, H, same, next]
  exact last_across Y _ c (by exact_mod_cast (show g*4^n ≠ 0 by positivity))
    (head n le_rfl i) (stop _)

/-- Every sufficiently large common multiple can make the cross-row
one-step error arbitrarily small, even after the gap weight is fixed. -/
theorem choose_length {ρ u ε : ℝ} (hρ : 1 < ρ) (hu : 0 < u) (he : 0 < ε)
    (C : ℝ) (d k q : ℕ) (hq : 0 < q) :
    ∃ n : ℕ, k ≤ n ∧ d + 2 < q*n ∧ C / (u * ρ^(q*n-1)) < ε := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / (ε*u)) hρ
  let n := k+d+m+3
  have hl : n ≤ q*n := Nat.le_mul_of_pos_left _ hq
  refine ⟨n, by unfold n; omega, by unfold n at *; omega, ?_⟩
  have hρ' : 0 < ρ := zero_lt_one.trans hρ
  rw [div_lt_iff₀ (by positivity), ← mul_assoc, mul_comm]
  exact (div_lt_iff₀ (mul_pos he hu)).mp
    (hm.trans_le (pow_le_pow_right₀ hρ.le (by unfold n at *; omega)))

section Low
variable [DecidableEq X]
abbrev Op (X : Type*) := Module.End ℂ (X → ℂ)

def columns (Y : Op X) (i : X) := Y (fun x => if x = i then 1 else 0)

def Good (Y : Op X) (b : ℝ) : Prop := Bound (columns Y) b

namespace Good
variable {Y D : Op X} {a b : ℝ}

theorem plus (hy : Good Y a) (hd : Good D b) : Good (Y+D) (a+b) :=
  Bound.add hy hd

theorem times (hy : Good Y a) (hd : Good D b) : Good (Y*D) (a*b) := by
  have split (i : X) : columns D i = ∑ j, columns D i j •
      (fun x => if x = j then (1:ℂ) else 0) := by
    funext x
    simp [Finset.sum_apply]
  have h (i x : X) :
      ‖columns (Y*D) i x‖ ≤ ∑ j, ‖columns Y j x‖ * ‖columns D i j‖ := by
    change ‖Y (columns D i) x‖ ≤ _
    nth_rw 1 [split i]
    rw [map_sum, Finset.sum_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_comm]
    exact le_rfl
  constructor
  · intro i
    apply (sum_le_sum (fun x _ => h i x)).trans
    rw [sum_comm]
    have ha := (sum_nonneg (fun j _ => norm_nonneg _)).trans (hy.1 i)
    apply le_trans _ (mul_le_mul_of_nonneg_left (hd.1 i) ha)
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hy.1 j) (norm_nonneg _)
  intro x
  apply (sum_le_sum (fun i _ => h i x)).trans
  rw [sum_comm]
  have hb := (sum_nonneg (fun i _ => norm_nonneg _)).trans (hd.2 x)
  apply le_trans _ (mul_le_mul_of_nonneg_right (hy.2 x) hb)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hd.2 j) (norm_nonneg _)

theorem power (hy : Good Y a) (k : ℕ) : Good (Y^k) (a^k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Bound.atoms (Function.Embedding.refl X) (fun _ => 1) zero_le_one (by simp)
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih.times hy

theorem sum_bound (s : Finset ℕ) (V : ℕ → Op X) (b : ℕ → ℝ)
    (h : ∀ i ∈ s, Good (V i) (b i)) : Good (∑ i ∈ s, V i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    constructor <;> intro i <;> simp [columns]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).plus (ih (fun j hj => h j (mem_insert_of_mem hj)))

end Good

/-- A dimension-independent Lipschitz majorant for the power map. -/
def cost (K : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => K^n + cost K n * K

theorem difference {Y D : Op X} {K δ : ℝ} (hy : Good Y K) (hd : Good D K)
    (h : Good (Y-D) δ) (k : ℕ) :
    Good (Y^k-D^k) (cost K k * δ) := by
  induction k with
  | zero =>
    simp only [pow_zero, sub_self, cost, zero_mul]
    constructor <;> intro i <;> simp [columns]
  | succ k ih =>
    have hu := ((hy.power k).times h).plus (ih.times hd)
    rw [mul_sub, sub_mul, sub_add_sub_cancel, ← pow_succ, ← pow_succ] at hu
    rw [cost, add_mul, mul_right_comm (cost K k)]
    exact hu

/-- Formula (9): for a prescribed accuracy and degree cutoff the one-step
tolerance is uniform in the ambient dimension, the reference shift and
the coefficients. Only the reference row/column bound `K` is needed. -/
theorem low_polynomials (d : ℕ) {K ε : ℝ} (hk : 0 ≤ K) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∀ (X : Type) [Fintype X] [DecidableEq X] (Y D : Op X),
      Good D K → Good (Y-D) δ → ∀ (a : ℕ → ℂ),
      Good ((∑ i ∈ range d, a i • Y^i) - ∑ i ∈ range d, a i • D^i)
        (ε * ∑ i ∈ range d, ‖a i‖) := by
  let b := ∑ i ∈ range d, cost (1+K) i
  have hn (i : ℕ) : 0 ≤ cost (1+K) i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [cost]; positivity
  have hb : 0 ≤ b := sum_nonneg (fun i _ => hn i)
  let δ := min (1:ℝ) (ε/(2+b))
  have hp : 0 < δ := lt_min zero_lt_one (by positivity)
  have hu := (le_div_iff₀ (show 0 < 2+b by positivity)).mp
    (show δ ≤ ε/(2+b) from min_le_right _ _)
  refine ⟨δ, hp, by linarith only [hu,hp,mul_nonneg hp.le hb], ?_⟩
  intro X _ _ Y D hd h a
  have hy := h.plus hd
  rw [sub_add_cancel] at hy
  have hy' : Good Y (1+K) := Bound.mono hy (add_le_add_right (min_le_left _ _) K)
  have hd' : Good D (1+K) := Bound.mono hd (le_add_of_nonneg_left zero_le_one)
  rw [← sum_sub_distrib, mul_sum]
  apply Good.sum_bound
  intro i hi
  have lin : a i • Y^i - a i • D^i = a i • (Y^i-D^i) := by
    apply LinearMap.ext
    intro x
    change a i • ((Y^i) x) - a i • ((D^i) x) = a i • ((Y^i) x - (D^i) x)
    exact (smul_sub _ _ _).symm
  rw [lin, mul_comm ε]
  have hi' : cost (1+K) i ≤ b := single_le_sum (fun j _ => hn j) hi
  have herr : cost (1+K) i * δ ≤ ε := by
    linarith only [hu, hp, mul_le_mul_of_nonneg_right hi' hp.le]
  exact Bound.scale (Bound.mono (difference hy' hd' h i) herr) (a i)

end Low

#print axioms Bound.mono
#print axioms Bound.add
#print axioms Bound.scale
#print axioms Bound.restrict
#print axioms Bound.atoms
#print axioms pad_bound
#print axioms affine_bound
#print axioms heads_bound
#print axioms choose_rows
#print axioms terminal_bound
#print axioms step
#print axioms across
#print axioms beyond
#print axioms defect_step
#print axioms defect_across
#print axioms head_across
#print axioms last_across
#print axioms last_matrix
#print axioms choose_length
#print axioms Good.plus
#print axioms Good.times
#print axioms Good.power
#print axioms Good.sum_bound
#print axioms difference
#print axioms low_polynomials
end OrbitRows
