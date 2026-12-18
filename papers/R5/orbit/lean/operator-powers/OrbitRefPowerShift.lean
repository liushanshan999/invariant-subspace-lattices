import OrbitRefPower

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Build
open Finset Module Layout
variable {J X : Type} {d m c : ℕ}

/-- Advancing one column never takes a fresh coordinate into the old head. -/
def refNext (p : Fresh J d m c) (h : p.val.2.2.val+1 < c) : Fresh J d m c :=
  ⟨(p.val.1, p.val.2.1, ⟨p.val.2.2.val+1,h⟩), fun hp => p.property
    ⟨hp.1, Nat.lt_trans (Nat.lt_succ_self _) hp.2⟩⟩

def refRate (w : ℕ → ℕ) (ρ : ℂ) (p : Fresh J d m c) : ℂ :=
  if p.val.2.2.val < w p.val.2.1.val then
    if p.val.2.2.val+1 < w p.val.2.1.val then 1 else 0
  else ρ

theorem rate_bound (w : ℕ → ℕ) {ρ : ℂ} (hr : 1 ≤ ‖ρ‖) (p : Fresh J d m c) :
    ‖refRate w ρ p‖ ≤ ‖ρ‖ := by
  unfold refRate
  split_ifs <;> simp [hr]

variable [DecidableEq J]

def refColumn (w : ℕ → ℕ) (ρ : ℂ) (p : Fresh J d m c) : Fresh J d m c → ℂ :=
  if h : p.val.2.2.val+1 < c then refRate w ρ p • unitCol (refNext p h) else 0

variable [Fintype J]

def refTail (J : Type) [Fintype J] [DecidableEq J] (d m c : ℕ) (w : ℕ → ℕ) (ρ : ℂ) :
    Op (Fresh J d m c) :=
  (Pi.basisFun ℂ _).constr ℂ (refColumn w ρ)

theorem ref_unit {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    (Pi.basisFun ℂ I) i = unitCol i := by
  funext x
  simp [Pi.basisFun_apply, Pi.single_apply, unitCol]

theorem ref_tail_col (w : ℕ → ℕ) (ρ : ℂ) (p : Fresh J d m c) :
    refTail J d m c w ρ (unitCol p) = refColumn w ρ p := by
  rw [← ref_unit]
  exact (Pi.basisFun ℂ _).constr_basis ℂ (refColumn w ρ) p

/-- Only one fresh predecessor can contribute to any output coordinate.
This gives the dimension-free bound in the reverse direction as well. -/
theorem ref_tail_good (J : Type) [Fintype J] [DecidableEq J] (d m c : ℕ)
    (w : ℕ → ℕ) {ρ : ℂ} (hr : 1 ≤ ‖ρ‖) :
    Good (refTail J d m c w ρ) ‖ρ‖ := by
  change Bound (fun p => refTail J d m c w ρ (unitCol p)) _
  simp only [ref_tail_col]
  constructor
  · intro p
    change ∑ x, ‖refColumn w ρ p x‖ ≤ _
    rw [refColumn]
    split
    · simpa [unitCol,apply_ite norm] using rate_bound w hr p
    · simp
  intro q
  by_cases hit : ∃ p : Fresh J d m c, ∃ h : p.val.2.2.val+1 < c, q = refNext p h
  · obtain ⟨p,h,rfl⟩ := hit
    rw [sum_eq_single p]
    · simpa [refColumn,h,unitCol] using rate_bound w hr p
    · intro z _ hz
      change ‖refColumn w ρ z (refNext p h)‖ = 0
      rw [refColumn]
      split
      · rename_i k
        have ne : refNext p h ≠ refNext z k := by
          intro e
          have f := congrArg Subtype.val e.symm
          have h1 := congrArg Prod.fst f
          have h2 := congrArg (fun y => y.2.1) f
          have h3 := congrArg (fun y => y.2.2.val) f
          exact hz (Subtype.ext (Prod.ext h1 (Prod.ext h2 (Fin.ext (Nat.succ.inj h3)))))
        simp [unitCol,ne]
      · simp
    · simp
  have zero (p : Fresh J d m c) : refColumn w ρ p q = 0 := by
    rw [refColumn]
    split
    · rename_i h
      have ne : q ≠ refNext p h := fun e => hit ⟨p,h,e⟩
      simp [unitCol, ne]
    · rfl
  simp [zero]

variable [DecidableEq X]
variable (l : Layout J (X ⊕ Fresh J d m c → ℂ) m c)
variable (hf : ∀ p : Fresh J d m c, l.atom p.val.1 p.val.2.1.val p.val.2.2.val = unitCol (.inr p))

omit [Fintype J] in
include hf in
theorem ref_fresh (p : Fresh J d m c) :
    l.D (unitCol (.inr p)) = Sum.elim (fun _ => 0) (refColumn l.width l.ρ p) := by
  rw [← hf p, l.ref_at _ p.val.2.1.isLt p.val.2.2.isLt, refColumn]
  by_cases h : p.val.2.2.val+1 < c
  · have next : l.atom p.val.1 p.val.2.1.val (p.val.2.2.val+1) =
        unitCol (.inr (refNext p h)) := hf (refNext p h)
    rw [dif_pos h, next, if_pos h, refRate]
    split_ifs <;> funext x <;> cases x <;> simp [unitCol]
  · have hw : ¬ p.val.2.2.val+1 < l.width p.val.2.1.val := by
      have := l.room p.val.2.1.val
      omega
    rw [dif_neg h, if_neg h, if_neg hw, ite_self]
    funext x
    cases x <;> rfl

variable [Fintype X]
include hf in
theorem split_ref (T : Op X)
    (ho : ∀ v, l.D (includeOld X _ v) = includeOld X _ (T v)) :
    l.D = paired T (refTail J d m c l.width l.ρ) := by
  apply (Pi.basisFun ℂ _).ext
  rintro (x|z)
  · rw [ref_unit,paired_left,← include_unit,ho]
  · rw [ref_unit,paired_right,ref_tail_col,ref_fresh l hf z]

variable {n : ℕ} {g u : ℝ}
variable (b : Basis (J × Fin d) ℂ (X → ℂ)) (A B ρ : ℂ)
  (hg : 0 < g) (hr : 1 < ‖ρ‖) (hc : d+2 < c) (hu : 0 < u)
  (T : Op X) (ht : Extends b T)

include ht in
/-- The fresh block does not depend on the basis or the two affine
coefficients. In particular two conjugate geometries have the same tail. -/
theorem geometric_ref (n : ℕ) :
    (geometric b A B ρ n hg hr hc hu).D =
      paired T (refTail J d (n+2) c (fun _ => d) ρ) :=
  split_ref (geometric b A B ρ n hg hr hc hu) (standard b A B ρ hg hr hc hu)
    T (old_action b A B ρ hg hr hc hu n T ht)

include ht in
theorem ref_power (n j : ℕ) {M : ℝ} (hj : Good (T^j) M) :
    Good ((geometric b A B ρ n hg hr hc hu).D ^ j) (max M (‖ρ‖^j)) := by
  rw [geometric_ref b A B ρ hg hr hc hu T ht, paired_power]
  exact paired_good hj ((ref_tail_good _ _ _ _ _ hr.le).power j)

include ht in
theorem ref_poly (n : ℕ) (s : Finset ℕ) (a : ℕ → ℂ) (hd : ‖ρ‖^d ≤ 2)
    (hs : ∀ j ∈ s, j ≤ d) (V : Op X) {M : ℝ} (hv : Good ((∑ j ∈ s, a j • T^j) - V) M) :
    Good ((∑ j ∈ s, a j • (geometric b A B ρ n hg hr hc hu).D ^ j) - paired V 0)
      (max M (2 * ∑ j ∈ s, ‖a j‖)) := by
  rw [geometric_ref b A B ρ hg hr hc hu T ht]
  exact paired_estimate (ref_tail_good _ _ _ _ _ hr.le) s a
    (fun j h => (pow_le_pow_right₀ hr.le (hs j h)).trans hd) hv

#print axioms rate_bound
#print axioms ref_unit
#print axioms ref_tail_col
#print axioms ref_tail_good
#print axioms ref_fresh
#print axioms split_ref
#print axioms geometric_ref
#print axioms ref_power
#print axioms ref_poly
end OrbitRows.Build
