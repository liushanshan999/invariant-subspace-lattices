import OrbitTriCost

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Layout
open Module Finset
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq X] {d c : ℕ}
    (b : Basis (J × Fin d × Fin c) ℂ (X → ℂ)) (l : J → Layout J (X → ℂ) d c)

def leading : Op X := b.constr ℂ fun p => (l p.1).mainCol p.1 p.2.1.val p.2.2.val

theorem grid_budget (F : Op X) {r : ℝ} (h : ∀ a : J, ∀ j : Fin d,
    ∑ i : Fin c, price b (a,j,i) * mass (F (b (a,j,i))) ≤ r) :
    Good F (Fintype.card J * (d * r)) := by
  refine Bound.mono (basis_budget b F) ?_
  rw [Fintype.sum_prod_type]
  have one (a : J) : ∑ p : Fin d × Fin c, price b (a,p) * mass (F (b (a,p))) ≤ d*r := by
    rw [Fintype.sum_prod_type]
    exact (sum_le_sum (fun j _ => h a j)).trans (by simp)
  exact (sum_le_sum (fun a _ => one a)).trans (by simp)

variable (hb : ∀ a, (l a).base = b) {L R K G P η : ℝ}
    (ctrl : ∀ a, (l a).Control d L R K G) (hp : 0 ≤ P)
    (pr : ∀ p, price b p ≤ P) (he : 0 ≤ η)
    (head : ∀ a, P * ((1+G*(1+(‖(l a).A‖+‖(l a).B‖))) * (‖(l a).u‖*R*L)) ≤ η)
include hb ctrl hp pr he head

theorem mix_step (D : Op X) (hd : ∀ a, (l a).D = D)
    (gap : ∀ a, P * (heights L (K*L) (‖(l a).A‖+‖(l a).B‖) d /
      (‖(l a).u‖*‖(l a).ρ‖^(c-1))) ≤ η) :
    Good (mix b l - D) (Fintype.card J * (d * (η+η))) := by
  apply grid_budget b
  intro a j
  have h := (l a).row_budget a j he he (fun i hi =>
    (mul_le_mul (show price (l a).base (a,j,i) ≤ P by rw [hb]; apply pr)
      ((ctrl a).head_cost a j.isLt hi) (mass_nonneg _) hp).trans (head a)) (fun i hi =>
    (mul_le_mul (show price (l a).base (a,j,i) ≤ P by rw [hb]; apply pr)
      ((ctrl a).gap_cost a j.isLt hi) (mass_nonneg _) hp).trans (gap a))
  rw [hb,hd] at h
  simpa only [LinearMap.sub_apply,mix,Basis.constr_basis] using h

omit he in
theorem mix_long (tri : ∀ a, (l a).Triangle) (gain : P * (K*L) ≤ η) :
    Good (mix b l ^ c - leading b l) (Fintype.card J * (d * (d * (η+η)))) := by
  apply grid_budget b
  intro a j
  have room := (l a).room 0
  rw [(tri a).width] at room
  have at_col (i : Fin c) :
      (mix b l ^ c - leading b l) (b (a,j,i)) =
      ((l a).Y ^ c) ((l a).atom a j.val i.val) - (l a).mainCol a j.val i.val := by
    rw [LinearMap.sub_apply,leading,Basis.constr_basis,← mix_raw_power b l hb a c j.isLt i.isLt,
      atom,dif_pos j.isLt,dif_pos i.isLt,hb]
  apply head_sum _ (by omega : d ≤ c)
  · intro i
    rw [at_col]
    refine (mul_le_mul (pr _) ((tri a).cost (ctrl a) a j.isLt i.isLt)
      (mass_nonneg _) hp).trans ?_
    rw [mul_add P]
    exact add_le_add gain (head a)
  · intro i hi
    rw [at_col,(tri a).outside a j.isLt i.isLt (by omega),mass_zero,mul_zero]

#print axioms grid_budget
#print axioms mix_step
#print axioms mix_long
end OrbitRows.Layout
