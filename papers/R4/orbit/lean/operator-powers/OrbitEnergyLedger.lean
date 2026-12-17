import OrbitEnergyMean
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy
open Finset

/-- At level m, E m can be the type of pairs of inputs; g is the
normalized distance and rem is the distance between ordinary terminal
truncations at N. Only the weights on the active interval are fixed. -/
structure Frame (E : ℕ → Type) (N L : ℕ) (p t : ℝ) where
  hp : 1 ≤ p
  ht : 0 ≤ t
  size : 1 ≤ L * t ∧ L * t ≤ 2
  g : ∀ m, E m → ℝ
  rem : ∀ m, E m → ℝ
  u : ∀ m, E (m+1) → E m
  v : ∀ m, E (m+1) → E m
  pos : ∀ m x, 0 ≤ g m x
  posRem : ∀ m x, 0 ≤ rem m x
  start : ∀ x, rem N x ≤ g N x
  right : ∀ m, N ≤ m → m < N+L → ∀ x, rem (m+1) x = rem m (v m x)
  split : ∀ m, N ≤ m → m < N+L → ∀ x,
    front t * g m (u m x)^p + back t * g m (v m x)^p ≤ g (m+1) x ^ p

def nu (t : ℝ) (N j : ℕ) := (back t) ^ (j-N)
def mu (t : ℝ) (N j : ℕ) := nu t N j * front t

variable {p t : ℝ} {N L m j : ℕ}

theorem nu_succ (t : ℝ) (h : N ≤ j) : nu t N (j+1) = nu t N j * back t := by
  unfold nu
  rw [show j+1-N = (j-N)+1 by omega, pow_succ]

theorem capacity (ht : 0 ≤ t) (upper : L * t ≤ 2) (h : m ≤ L) :
    (1+t)^m ≤ Real.exp 2 := by
  have he : 1+t ≤ Real.exp t := by rw [add_comm]; exact Real.add_one_le_exp t
  exact (pow_le_pow_left₀ (by positivity) he m).trans (by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) ht).trans upper)

theorem price (ht : 0 ≤ t) (size : 1 ≤ L*t ∧ L*t ≤ 2) (h : j < N+L) (hj : N ≤ j) :
    1 ≤ (Real.exp 2 * L) * mu t N j := by
  have hq := capacity ht size.2 (show j-N+1 ≤ L by omega)
  have hpos : 0 < (1+t)^(j-N+1) := by positivity
  have he : mu t N j = t / (1+t)^(j-N+1) := by
    rw [mu,nu,back,front,one_div,inv_pow,pow_succ,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
    ring
  rw [he,← mul_div_assoc,le_div_iff₀ hpos,one_mul,mul_assoc]
  exact hq.trans (le_mul_of_one_le_right (Real.exp_pos _).le size.1)

namespace Frame
variable {E : ℕ → Type} (s : Frame E N L p t)

def read (j : ℕ) : ∀ m, E m → ℝ
  | 0, _ => 0
  | m+1, x => if j = m then s.rem m (s.u m x) else
    mix p t (read j m (s.u m x)) (read j m (s.v m x))

theorem read_nonneg (j m : ℕ) (x : E m) : 0 ≤ s.read j m x := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [read]
    split
    · exact s.posRem _ _
    exact mix_nonneg p s.ht (ih _) (ih _)

theorem charge (m : ℕ) (x : E (m+1)) : s.read m (m+1) x = s.rem m (s.u m x) := by
  rw [read,if_pos rfl]

theorem carry (h : j < m) (x : E (m+1)) :
    s.read j (m+1) x = mix p t (s.read j m (s.u m x)) (s.read j m (s.v m x)) := by
  rw [read,if_neg h.ne]

def total (m : ℕ) (x : E m) := ∑ j ∈ Ico N m, mu t N j * s.read j m x ^ p

theorem total_next (h : N ≤ m) (x : E (m+1)) :
    s.total (m+1) x = front t * s.total m (s.u m x) + back t * s.total m (s.v m x) +
      mu t N m * s.rem m (s.u m x) ^ p := by
  unfold total
  rw [sum_Ico_succ_top h,s.charge,mul_sum,mul_sum,← sum_add_distrib]
  refine congrArg (fun z => z + mu t N m * s.rem m (s.u m x) ^ p) (sum_congr rfl ?_)
  intro j hj
  rw [s.carry (mem_Ico.mp hj).2,mix_power s.hp s.ht (s.read_nonneg _ _ _) (s.read_nonneg _ _ _)]
  ring

/-- Equation (21), including the unspent part in the terminal branch. -/
theorem ledger (hm : N ≤ m) (hl : m ≤ N+L) (x : E m) :
    s.total m x + nu t N m * s.rem m x ^ p ≤ s.g m x ^ p := by
  induction m, hm using Nat.le_induction with
  | base =>
    simpa [total,nu] using Real.rpow_le_rpow (s.posRem _ x) (s.start x) (zero_le_one.trans s.hp)
  | succ m h ih =>
    have hi := ih (by omega)
    obtain ⟨hf,hb,_⟩ := weights s.ht
    rw [s.total_next h,s.right m h hl,nu_succ _ h,mu]
    refine le_trans ?_ (s.split m h hl x)
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (hi (s.u m x)) hf)
      (mul_le_mul_of_nonneg_left (hi (s.v m x)) hb))
    exact le_of_eq (by ring)

/-- Equation (21) gives the sharper constant exp(2) since the last
factor of `1+t` is already included in the count `j-N+1 ≤ L`. -/
theorem average (hm : N ≤ m) (hl : m ≤ N+L) (x : E m) :
    ∑ j ∈ Ico N m, s.read j m x ≤ Real.exp 2 * L * s.g m x := by
  have hL : 0 < L := by
    by_contra! h
    have ha := s.size.1
    norm_num [Nat.eq_zero_of_le_zero h] at ha
  apply sum_bound _ _ s.hp (fun j _ => s.read_nonneg j m x) hL
    (Real.one_le_exp (by norm_num)) (s.pos m x) (by rw [Nat.card_Ico]; omega)
  have htotal : s.total m x ≤ s.g m x ^ p := by
    have hn := (weights s.ht).2.1
    have hx := s.posRem m x
    exact (le_add_of_nonneg_right (by unfold nu; positivity : 0 ≤ nu t N m * s.rem m x ^ p)).trans
      (s.ledger hm hl x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ Real.exp 2 * L))
  unfold total
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (Real.rpow_nonneg (s.read_nonneg _ _ _) _)
    (price s.ht s.size (lt_of_lt_of_le (mem_Ico.mp hj).2 hl) (mem_Ico.mp hj).1)

end Frame

#print axioms nu_succ
#print axioms capacity
#print axioms price
#print axioms Frame.read_nonneg
#print axioms Frame.charge
#print axioms Frame.carry
#print axioms Frame.total_next
#print axioms Frame.ledger
#print axioms Frame.average
#check @Frame.ledger
#check @Frame.average
end OrbitClosed.Energy
