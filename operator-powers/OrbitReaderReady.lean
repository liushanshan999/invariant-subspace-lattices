import OrbitReaderRounds
import OrbitRoundSpend

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy Filter Topology
open scoped ENNReal
variable {X J Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)]
    {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (g : a.Copies Z) (p : Scale)

def Ready (i : P) (y : Space p) (N L : ℕ) : Prop :=
  ∃ (F : ∀ n, (X n → ℂ) → (X n → ℂ)) (t : ∀ n, Traces (r.cuts p) i n) (A : ℝ),
    0 ≤ A ∧ (∀ x, F N x = 0) ∧ d.ProofAt p N L t F y r.β ∧ g.FieldFit p F r.β A

/-- The local fields need only exist once the chosen target and exponent
have entered the schedule. No uniformity in the exponent is requested. -/
def Prepared : Prop :=
  ∀ i, i ≠ ⊥ → ∀ y ∈ f.color p i, ∀ᶠ k in atTop,
    d.Ready g p i y (if p.val = ∞ then Round.beginMax k else Round.beginFinite k)
      (if p.val = ∞ then k+1 else Round.duration (Round.weight k) p.val.toReal)

theorem round_amounts {Q : ℕ → ℝ → Prop} (h : ∀ᶠ k in atTop, ∃ z, Q k z) :
    ∃ A : ℕ → ℝ, ∀ᶠ k in atTop, Q k (A k) := by
  classical
  refine ⟨fun k => if e : ∃ z, Q k z then e.choose else 0,?_⟩
  filter_upwards [h] with k hk
  rw [dif_pos hk]
  exact hk.choose_spec

theorem price_decay (hp : p.val ≠ ∞) :
    Tendsto (fun k => Round.weight k * (d.slots p hp).C (Round.beginFinite k))
      atTop (𝓝 0) := by
  apply squeeze_zero (fun k => mul_nonneg (Round.weight_pos k).le
    ((d.slots p hp).Cpos _).le) _ ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp (tendsto_add_atTop_nat 1))
  intro k
  exact (mul_le_mul_of_nonneg_left ((d.slots p hp).C_le_pow _) (Round.weight_pos k).le).trans_eq
    (Round.paid _ _)

theorem active_batch (hp : p.val ≠ ∞) (weight : d.t = Round.a) {cap : ℕ → ℝ}
    (cost : r.β = Round.b cap) (ok : ∀ n, 0 < cap n)
    {k : ℕ} (hk : p.val.toReal ≤ (k+1 : ℕ)) :
    Batch (d.slots p hp) (Round.beginFinite k)
      (Round.duration (Round.weight k) p.val.toReal) (Round.weight k) := by
  obtain ⟨pos,_,_,_,len,mass⟩ := Round.active (real_one_le p hp) hk
  refine d.finite_batch p hp pos mass ?_ ?_
  · intro n hn hl
    rw [weight]
    exact Round.finite_weight hn (hl.trans_le (Nat.add_le_add_left len _))
  intro n hn hl
  rw [cost]
  exact Round.spent cap ok hn (hl.le.trans (Nat.add_le_add_left len _))

#print axioms round_amounts
#print axioms price_decay
#print axioms active_batch
#check @Ready
#check @Prepared
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
