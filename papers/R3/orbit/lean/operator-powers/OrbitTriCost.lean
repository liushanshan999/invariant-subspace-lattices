import OrbitTriAcross

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Layout
open Module Finset
variable {J X : Type} [Fintype J] [Fintype X] {d c : ℕ}

/-- The leading term of the long power. On the old space this is the
node times the shift. Off it, this is a partial permutation. -/
def mainCol (l : Layout J (X → ℂ) d c) (a : J) (j i : ℕ) : X → ℂ :=
  if j = 0 ∧ i < d then l.B • l.D (l.atom a j i)
  else if j+i+1 = d then 0 else l.atom a (j+1) i

variable {l : Layout J (X → ℂ) d c} {L R K G : ℝ}
    (t : l.Triangle) (w : l.Control d L R K G)
include t

omit [Fintype X] in
theorem Triangle.outside (a : J) {j i : ℕ} (hj : j < d) (hi : i < c) (hw : d ≤ j+i) :
    (l.Y ^ c) (l.atom a j i) - l.mainCol a j i = 0 := by
  rw [mainCol,if_neg (by omega),if_neg (by omega),t.gap_move a hj hi hw,sub_self]

include w in
theorem Triangle.cost (a : J) {j i : ℕ} (hj : j < d) (hi : i < c) :
    mass ((l.Y ^ c) (l.atom a j i) - l.mainCol a j i) ≤
      K*L + (1+G*(1+(‖l.A‖+‖l.B‖))) * (‖l.u‖*R*L) := by
  have hp := w.pos
  have hq := w.gpos
  have hr := w.rpos
  have hk := w.kpos
  have hh : 0 ≤ ‖l.u‖*R*L := by positivity
  by_cases hw : d ≤ j+i
  · rw [t.outside a hj hi hw,mass_zero]
    positivity
  cases j with
  | zero =>
    rw [mainCol,if_pos (by omega),t.old_move a (by omega)]
    split
    · rw [mass_smul]
      exact (mul_le_mul (w.ghigh 0) (w.atoms a _ _) (mass_nonneg _) hk).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (w.gap_mass a (by rw [t.width]; omega) (by omega)).trans
        ((le_mul_of_one_le_left hh (le_add_of_nonneg_right (by positivity))).trans
          (le_add_of_nonneg_left (by positivity)))
  | succ j =>
    rw [mainCol,if_neg (by omega)]
    split
    · rw [sub_zero,← inv_smul_smul₀ (l.hg j) ((l.Y ^ c) (l.atom a (j+1) i)),
        t.head_move a (by omega),mass_smul]
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hk hp))
      rw [add_mul 1,one_mul,mul_assoc G,add_mul 1,one_mul,add_mul]
      refine le_trans ?_ (le_add_of_nonneg_left hh)
      apply mul_le_mul (w.glow j) _ (mass_nonneg _) hq
      refine (mass_triangle _ _).trans (add_le_add
        (w.gap_mass _ (by rw [t.width]; omega) (by omega)) ?_)
      rw [mass_smul]
      exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (w.gap_mass _ (by rw [t.width]; omega) (by omega))
          (norm_nonneg _))
    · rw [t.head_move_inside a (by omega),sub_self,mass_zero]
      positivity

omit t in
theorem head_sum (f : Fin c → ℝ) (hc : d ≤ c) {r : ℝ}
    (small : ∀ i, f i ≤ r) (off : ∀ i, d ≤ i.val → f i = 0) :
    ∑ i, f i ≤ d * r := by
  let e : Fin d ↪ Fin c := ⟨fun i => ⟨i.val,i.isLt.trans_le hc⟩,
    fun _ _ h => Fin.ext (congrArg (@Fin.val c) h)⟩
  have eq : ∑ i, f i = ∑ i ∈ univ.image e, f i := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ h
    apply off
    by_contra! hi
    exact h (mem_image.mpr ⟨⟨i.val,hi⟩,mem_univ _,rfl⟩)
  rw [eq,sum_image e.injective.injOn]
  exact (sum_le_sum (fun i _ => small (e i))).trans (by simp)

#print axioms Triangle.outside
#print axioms Triangle.cost
#print axioms head_sum
end OrbitRows.Layout
