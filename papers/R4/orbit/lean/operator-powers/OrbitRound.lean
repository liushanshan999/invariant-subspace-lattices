import OrbitSplice
import OrbitRefPowerShift

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Round
open OrbitRows OrbitRows.Splice OrbitRows.Build Finset Module

abbrev Seed (d : ℕ) := Unit × Fin d

def start (d : ℕ) : Op (Seed d) :=
  shift (Pi.basisFun ℂ _) (fun _ _ => 1/8)

def first (d : ℕ) : Basis (Unit × Fin d) ℂ (Seed d → ℂ) :=
  chain (Pi.basisFun ℂ _) (fun _ _ => 0) (show (1:ℂ)/8 ≠ 0 by norm_num)

def chart (d : ℕ) := LinearEquiv.refl ℂ (Seed d → ℂ)

theorem extends_first (d : ℕ) : Extends (first d) (start d) := by
  have hs : patch (fun (_ : Unit) (_ : ℕ) => (0:ℂ)) (1/8) = fun _ _ => 1/8 := by
    funext a i
    simp [patch]
  unfold start
  rw [← hs]
  exact Splice.full _ _ (by norm_num)

theorem start_col {d : ℕ} (p : Seed d) :
    start d (unitCol p) =
      if h : p.2.val+1 < d then (1/8:ℂ) • unitCol ((p.1,⟨p.2.val+1,h⟩) : Seed d)
      else 0 := by
  obtain ⟨a,i⟩ := p
  rw [start,← ref_unit,action]
  simp only [ref_unit]

theorem start_good (d : ℕ) : Good (start d) (1/8) := by
  change Bound (fun p => start d (unitCol p)) _
  constructor
  · intro p
    simp only [start_col]
    split
    · norm_num [unitCol,apply_ite norm]
    norm_num
  intro q
  by_cases hit : ∃ p : Seed d, ∃ h : p.2.val+1 < d, q = (p.1,⟨p.2.val+1,h⟩)
  · obtain ⟨p,h,rfl⟩ := hit
    rw [sum_eq_single p]
    · norm_num [start_col,h,unitCol]
    · intro z _ hz
      change ‖start d (unitCol z) (p.1,⟨p.2.val+1,h⟩)‖ = 0
      rw [start_col]
      split
      · rename_i k
        have ne : ((p.1,⟨p.2.val+1,h⟩) : Seed d) ≠ (z.1,⟨z.2.val+1,k⟩) := by
          intro e
          have snd := congrArg (fun y => y.2.val) e.symm
          exact hz (Prod.ext (Subsingleton.elim _ _) (Fin.ext (Nat.succ.inj snd)))
        simp [unitCol,ne]
      simp
    simp
  have zero (p : Seed d) : start d (unitCol p) q = 0 := by
    rw [start_col]
    split
    · rename_i h
      have ne : q ≠ (p.1,⟨p.2.val+1,h⟩) := fun e => hit ⟨p,h,e⟩
      simp [unitCol,ne]
    rfl
  norm_num [zero]

theorem initial {d : ℕ} (hd : 5 ≤ d) :
    Fintype.card (Unit × Bool) + 2 < d ∧ Extends (first d) (start d) ∧
    (∀ x, chart d x = x) ∧ (chart d).conj (start d) = start d ∧
    Good (start d) (1/8) ∧ Good ((chart d).conj (start d)) (1/8) := by
  refine ⟨?_,extends_first d,fun _ => rfl,?_,start_good d,?_⟩
  · simp
    omega
  · ext x
    rfl
  exact start_good d

#print axioms extends_first
#print axioms start_col
#print axioms start_good
#print axioms initial
end OrbitSeq.Round
