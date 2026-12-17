import OrbitBuild

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Layout
open Module
variable {J E : Type} [AddCommGroup E] [Module ℂ E] [Fintype J] {m c : ℕ}

/-- Select a different recursion on each colour, while all the raw
coordinates still belong to one and the same oblique basis. -/
def mix (b : Basis (J × Fin m × Fin c) ℂ E) (l : J → Layout J E m c) :
    Module.End ℂ E := b.constr ℂ fun p => (l p.1).Y (b p)

variable (b : Basis (J × Fin m × Fin c) ℂ E) (l : J → Layout J E m c)
    (hb : ∀ a, (l a).base = b)
include hb

theorem mix_atom (a : J) (j i : ℕ) :
    mix b l ((l a).atom a j i) = (l a).Y ((l a).atom a j i) := by
  rw [atom,hb]
  split
  · split
    · rw [mix,Basis.constr_basis]
    · rw [map_zero,map_zero]
  · rw [map_zero,map_zero]

theorem mix_h (a : J) (j i : ℕ) :
    mix b l ((l a).h a j i) = (l a).Y ((l a).h a j i) := by
  induction j generalizing i with
  | zero =>
    rw [h]
    split <;> simp only [map_smul,mix_atom b l hb]
  | succ j ih =>
    rw [h]
    split <;> simp only [map_add,map_smul,ih,mix_atom b l hb]

theorem mix_power (a : J) (n : ℕ) {j i : ℕ} (hj : j < m) (hi : i < c) :
    (mix b l ^ n) ((l a).h a j i) = ((l a).Y ^ n) ((l a).h a j i) := by
  induction n generalizing j i with
  | zero => rw [pow_zero,pow_zero]
  | succ n ih =>
    rw [pow_succ,pow_succ (l a).Y,Module.End.mul_apply,Module.End.mul_apply,
      mix_h b l hb,(l a).shift a hj hi]
    split_ifs <;> first | apply ih <;> omega | rw [map_zero,map_zero]

theorem mix_raw_power (a : J) (n : ℕ) {j i : ℕ} (hj : j < m) (hi : i < c) :
    (mix b l ^ n) ((l a).atom a j i) = ((l a).Y ^ n) ((l a).atom a j i) := by
  by_cases hi' : i < (l a).width j
  · cases j with
    | zero =>
      have h0 := mix_power b l hb a n hj hi
      rwa [h,if_pos hi'] at h0
    | succ j =>
      have room := (l a).room (j+1)
      apply smul_right_injective E ((l a).hg j)
      dsimp only
      rw [← map_smul,← map_smul,← (l a).head a hi',map_sub,map_sub,map_add,map_add,
        map_smul,map_smul,map_smul,map_smul,mix_power b l hb a n hj hi,
        mix_power b l hb a n (by omega : j < m) hi,
        mix_power b l hb a n (by omega : j < m) (by omega : i+1 < c)]
  have eq := mix_power b l hb a n hj hi
  rw [(l a).gap a (not_lt.mp hi'),map_smul,map_smul] at eq
  exact smul_right_injective E (mul_ne_zero (l a).hu (pow_ne_zero i (l a).hρ)) eq

theorem mix_nil (hm : 0 < m) : mix b l ^ (m*c) = 0 := by
  apply b.ext
  rintro ⟨a,j,i⟩
  have ha := mix_raw_power b l hb a (m*c) j.isLt i.isLt
  rw [(l a).nil hm,atom,dif_pos j.isLt,dif_pos i.isLt,hb] at ha
  exact ha

#print axioms mix_atom
#print axioms mix_h
#print axioms mix_power
#print axioms mix_raw_power
#print axioms mix_nil
end OrbitRows.Layout
