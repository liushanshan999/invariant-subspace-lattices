import OrbitChain

set_option autoImplicit false
noncomputable section
namespace OrbitRows

variable {X : Type*} [Fintype X]

theorem mass_nonneg (v : X → ℂ) : 0 ≤ mass v := Finset.sum_nonneg fun _ _ => norm_nonneg _

def heights (r K a : ℝ) : ℕ → ℝ
  | 0 => r
  | j+1 => (1+a) * heights r K a j + K

theorem heights_growth {r K a : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (ha : 0 ≤ a) :
    Monotone (heights r K a) := by
  apply monotone_nat_of_le_succ
  intro j
  induction j with
  | zero => simp only [heights]; nlinarith
  | succ j ih =>
    conv_rhs => rw [heights]
    conv_lhs => rw [heights]
    exact add_le_add_right (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1+a)) K

namespace Layout
variable {J : Type*} {m c : ℕ} (l : Layout J (X → ℂ) m c)

/-- The original basis and the geometric parameters. Nothing here
refers to the shifted operator. `L` bounds the old vectors and all
fresh atoms; in standard fresh coordinates the latter have mass one. -/
structure Control (d : ℕ) (L R K G : ℝ) : Prop where
  pos : 0 ≤ L
  rho : 1 < ‖l.ρ‖
  growth : ‖l.ρ‖^(d+1) ≤ R
  small : ‖l.u‖ * R ≤ 1
  short : ∀ j, l.width j ≤ d
  slope : ∀ j, l.width j ≤ l.width (j+1) + 1
  diagonal : ∀ j, l.A = 0 ∨ l.width j ≤ l.width (j+1)
  ghigh : ∀ j, ‖l.g j‖ ≤ K
  glow : ∀ j, ‖(l.g j)⁻¹‖ ≤ G
  atoms : ∀ a j i, mass (l.atom a j i) ≤ L

namespace Control
variable {l} {d : ℕ} {L R K G : ℝ} (w : l.Control d L R K G)
include w

theorem rpos : 0 ≤ R := (pow_nonneg (norm_nonneg _) _).trans w.growth

theorem kpos : 0 ≤ K := (norm_nonneg _).trans (w.ghigh 0)

theorem gpos : 0 ≤ G := (norm_nonneg _).trans (w.glow 0)

theorem gap_mass (a : J) {j i : ℕ} (hw : l.width j ≤ i) (hi : i ≤ d+1) :
    mass (l.h a j i) ≤ ‖l.u‖ * R * L := by
  rw [l.gap a hw, mass_smul, norm_mul, norm_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ w.rho.le hi).trans w.growth) (norm_nonneg _)) (w.atoms a j i)
    (mass_nonneg _) (mul_nonneg (norm_nonneg _) w.rpos)

theorem height (a : J) {j i : ℕ} (hi : i ≤ d+1) :
    mass (l.h a j i) ≤ heights L (K*L) (‖l.A‖+‖l.B‖) j := by
  have mon := heights_growth w.pos (mul_nonneg w.kpos w.pos)
    (add_nonneg (norm_nonneg l.A) (norm_nonneg l.B))
  induction j generalizing i with
  | zero =>
    by_cases hw : i < l.width 0
    · rw [h, if_pos hw, heights]
      exact w.atoms a _ _
    rw [heights]
    exact (w.gap_mass a (not_lt.mp hw) hi).trans (mul_le_of_le_one_left w.pos w.small)
  | succ j ih =>
    by_cases hw : i < l.width (j+1)
    · have hi' : i+1 ≤ d+1 := by have := w.short (j+1); omega
      rw [h, if_pos hw, heights]
      refine (mass_plus _ _).trans (add_le_add ((mass_plus _ _).trans ?_) ?_)
      · rw [mass_smul, mass_smul, add_mul 1, one_mul, add_mul]
        have hp : 0 ≤ heights L (K*L) (‖l.A‖+‖l.B‖) j := w.pos.trans (mon (Nat.zero_le j))
        exact (add_le_add (mul_le_mul_of_nonneg_left (ih hi) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (ih hi') (norm_nonneg _))).trans
            (le_add_of_nonneg_left hp)
      rw [mass_smul]
      exact mul_le_mul (w.ghigh _) (w.atoms a _ _) (mass_nonneg _) w.kpos
    exact (w.gap_mass a (not_lt.mp hw) hi).trans
      ((mul_le_of_le_one_left w.pos w.small).trans (mon (Nat.zero_le _)))

variable [Fintype J]

theorem head_cost (a : J) {j i : ℕ} (hj : j < m) (hi : i+1 = l.width j) :
    mass ((l.Y-l.D) (l.atom a j i)) ≤
      (1+G*(1+(‖l.A‖+‖l.B‖))) * (‖l.u‖ * R * L) := by
  have hp := w.gpos
  have hq := w.rpos
  have hl := w.pos
  have hd := w.short j
  cases j with
  | zero =>
    rw [l.old_edge a hj hi]
    exact (w.gap_mass a hi.ge (by omega)).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
  | succ j =>
    rw [l.head_edge a hj hi, mass_smul]
    have ha : mass (l.A • l.h a j (i+1)) ≤ ‖l.A‖ * (‖l.u‖ * R * L) := by
      rcases w.diagonal j with h | h
      · rw [h, zero_smul, mass_zero, norm_zero, zero_mul]
      rw [mass_smul]
      exact mul_le_mul_of_nonneg_left (w.gap_mass a (by omega) (by omega)) (norm_nonneg _)
    have hb : mass (l.B • l.h a j (i+2)) ≤ ‖l.B‖ * (‖l.u‖ * R * L) := by
      have := w.slope j
      rw [mass_smul]
      exact mul_le_mul_of_nonneg_left (w.gap_mass a (by omega) (by omega)) (norm_nonneg _)
    rw [add_mul 1, one_mul, mul_assoc G, add_mul 1, one_mul, add_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact mul_le_mul (w.glow j) ((mass_triangle _ _).trans (add_le_add
      (w.gap_mass a hi.ge (by omega)) ((mass_plus _ _).trans (add_le_add ha hb))))
      (mass_nonneg _) hp

theorem gap_cost (a : J) {j i : ℕ} (hj : j < m) (hi : i+1 = c) :
    mass ((l.Y-l.D) (l.atom a j i)) ≤
      heights L (K*L) (‖l.A‖+‖l.B‖) m / (‖l.u‖*‖l.ρ‖^(c-1)) := by
  have mon := heights_growth w.pos (mul_nonneg w.kpos w.pos)
    (add_nonneg (norm_nonneg l.A) (norm_nonneg l.B))
  rw [l.gap_edge a hj hi, mass_smul, norm_inv, norm_mul, norm_pow,
    div_eq_inv_mul, show c-1 = i by omega]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split
  · exact (w.height a (by omega)).trans (mon (by omega))
  rw [mass_zero]
  exact w.pos.trans (mon (Nat.zero_le m))

variable [DecidableEq X]

theorem direct {P : ℝ} (hp : 0 ≤ P) (hP : ∀ i, price l.base i ≤ P) :
    Good (l.Y-l.D) (Fintype.card J * (m * (
      P * ((1+G*(1+(‖l.A‖+‖l.B‖))) * (‖l.u‖ * R * L)) +
      P * (heights L (K*L) (‖l.A‖+‖l.B‖) m / (‖l.u‖*‖l.ρ‖^(c-1)))))) := by
  have hg := w.gpos
  have hr := w.rpos
  have hl := w.pos
  have mon := heights_growth w.pos (mul_nonneg w.kpos w.pos)
    (add_nonneg (norm_nonneg l.A) (norm_nonneg l.B))
  have hh : 0 ≤ heights L (K*L) (‖l.A‖+‖l.B‖) m := hl.trans (mon (Nat.zero_le m))
  apply l.step_bound (by positivity) (by positivity)
  · intro a j i hi
    exact mul_le_mul (hP _) (w.head_cost a j.isLt hi) (mass_nonneg _) hp
  · intro a j i hi
    exact mul_le_mul (hP _) (w.gap_cost a j.isLt hi) (mass_nonneg _) hp

end Control

/-- The tolerance is chosen before the ambient space and before the
row length. The hypothesis on the inverse basis concerns the original
coordinates, never the badly conditioned recursive chain basis. -/
theorem polynomial_budget (p : ℕ) {ε M : ℝ} (he : 0 < ε) (hm : 0 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∀ (J X : Type) [Fintype J] [Fintype X] [DecidableEq X]
      {d m c : ℕ} (l : Layout J (X → ℂ) m c) {L R K G P : ℝ},
      l.Control d L R K G → 0 ≤ P → (∀ i, price l.base i ≤ P) → Good l.D M →
      Fintype.card J * (m * (
        P * ((1+G*(1+(‖l.A‖+‖l.B‖))) * (‖l.u‖ * R * L)) +
        P * (heights L (K*L) (‖l.A‖+‖l.B‖) m / (‖l.u‖*‖l.ρ‖^(c-1))))) ≤ δ →
      ∀ a : ℕ → ℂ,
        Good ((∑ i ∈ Finset.range p, a i • l.Y^i) - ∑ i ∈ Finset.range p, a i • l.D^i)
          (ε * ∑ i ∈ Finset.range p, ‖a i‖) := by
  obtain ⟨δ,hδ,heδ,H⟩ := low_polynomials p hm he
  refine ⟨δ,hδ,heδ,?_⟩
  intro J X _ _ _ d m c l L R K G P w hp hP hd small a
  exact H X l.Y l.D hd (Bound.mono (w.direct hp hP) small) a

end Layout
#print axioms mass_nonneg
#print axioms heights_growth
#print axioms Layout.Control.rpos
#print axioms Layout.Control.kpos
#print axioms Layout.Control.gpos
#print axioms Layout.Control.gap_mass
#print axioms Layout.Control.height
#print axioms Layout.Control.head_cost
#print axioms Layout.Control.gap_cost
#print axioms Layout.Control.direct
#print axioms Layout.polynomial_budget
end OrbitRows
