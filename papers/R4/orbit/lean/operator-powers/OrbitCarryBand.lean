import OrbitLaneAction

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open Module Build OrbitField OrbitInsert Finset
variable {J X Y E : Type} [Fintype X] [Fintype Y] [PseudoMetricSpace E] {d B : ℕ}

theorem window_sub {b : Basis (J × Fin d) ℂ (X → ℂ)} {T : Op X} {U V : Act X}
    (hu : Window b T B U) (hv : Window b T B V) : Window b T B (U-V) := by
  obtain ⟨a,h⟩ := hu
  obtain ⟨c,g⟩ := hv
  refine ⟨fun j i => a j i - c j i,?_⟩
  intro j i
  rw [ContinuousLinearMap.sub_apply,h,g,← LinearMap.sub_apply,← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun l _ => (sub_smul (a j l) (c j l) (T^l)).symm

theorem old_price [DecidableEq X] (U : Act X) {M : ℝ} (h : ‖U‖ ≤ M) :
    Good U.toLinearMap (Fintype.card X * M) := by
  have entry (i j : X) : ‖U (unitCol i) j‖ ≤ M := by
    have hi : ‖unitCol i‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro x
      by_cases he : x = i <;> simp [unitCol,he]
    exact (norm_le_pi_norm _ _).trans ((U.le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hi).trans h))
  constructor
  · intro i
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun j _ => entry i j))
  intro j
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun i _ => entry i j))

def raw (U : Bool → Act X) : Bool → Op X := fun k => (U k).toLinearMap

def eval (s : Finset ℕ) (P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)) (C : Op Y) :
    (Bool → Act X) →ₗ[ℂ] Act Y where
  toFun U := cont (∑ j ∈ s, P (raw U) j • C^j)
  map_add' U V := by
    rw [show raw (U+V) = raw U + raw V from rfl,map_add]
    simp only [Pi.add_apply,add_smul,sum_add_distrib]
    rfl
  map_smul' t U := by
    rw [show raw (t • U) = t • raw U from rfl,map_smul]
    change cont (∑ j ∈ s, (t * P (raw U) j) • C^j) =
      cont (t • (∑ j ∈ s, P (raw U) j • C^j))
    rw [smul_sum]
    exact congrArg cont (sum_congr rfl fun _ _ => (smul_smul _ _ _).symm)

theorem eval_window (s : Finset ℕ) (P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)) (C : Op Y)
    (p : Basis (J × Fin d) ℂ (Y → ℂ)) (hs : s ⊆ Ico B d)
    (t : ℝ) (U : Bool → Act X) : Window p C B ((t : ℂ) • eval s P C U) := by
  refine ⟨fun _ j => if j ∈ s then (t : ℂ) * P (raw U) j else 0,?_⟩
  intro a i
  rw [← sum_subset hs (by intro j _ hj; simp [hj])]
  change ((t : ℂ) • (∑ j ∈ s, P (raw U) j • C^j) : Op Y) (p (a,i)) = _
  rw [smul_sum]
  congr 1
  exact sum_congr rfl fun j hj => by simp only [hj,if_true,smul_smul]

#print axioms window_sub
#print axioms old_price
#print axioms eval_window
end OrbitRows.Splice.Geo.Carry
