import OrbitSeqStep

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Copies
open OrbitRows Finset

def debt (w : ℕ → ℝ) (m : ℕ) (e : ℝ) (j : ℕ) := e + (w (m+1) - w j) * e

def cap (m : ℕ) (e b : ℝ) (j : ℕ) := if j = m+1 then b else max b (2*e)

theorem debt_next (w : ℕ → ℝ) (m : ℕ) (e : ℝ) (j : ℕ) :
    debt w m e (j+1) = debt w m e j + (w j - w (j+1))*e := by
  unfold debt
  rw [add_assoc,← add_mul,sub_add_sub_cancel]

theorem cap_next (m : ℕ) (e b : ℝ) (j : ℕ) (hj : m+1 ≤ j) :
    cap m e b (j+1) = max (cap m e b j) (2*e) := by
  unfold cap
  rw [if_neg (show j+1 ≠ m+1 by omega)]
  split
  · rfl
  · rw [max_assoc,max_self]

variable {I J : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)] {a : Windows I}
    {g : a.Copies J} {m : ℕ} {e b : ℝ} {U V : Op (I m)} {s : Finset ℕ} {c : ℕ → ℂ}
    (h : g.Fit m e b U V s c)
include h

theorem Fit.pos_cost : 0 ≤ e := (sum_nonneg fun _ _ => norm_nonneg _).trans h.mass

theorem Fit.debt_nonneg (j : ℕ) (hj : m+1 ≤ j) :
    0 ≤ debt a.w m e j :=
  add_nonneg h.pos_cost (mul_nonneg (sub_nonneg.mpr (a.dec hj)) h.pos_cost)

theorem Fit.cap_nonneg (j : ℕ) : 0 ≤ cap m e b j := by
  unfold cap
  split
  · exact h.nonneg
  · exact h.nonneg.trans (le_max_left _ _)

/-- Both comparisons are finite and independent of the sequence norm.
Their difference is confined to the original physical window, so the
entire complement is controlled by the auxiliary comparison alone. -/
theorem Fit.comparison (j : ℕ) (hj : m+1 ≤ j) :
    ∃ H K : Op (I j),
      Good (poly s c (a.T j) - H) (debt a.w m e j) ∧
      Good (poly s c (g.A j) - K) (debt a.w m e j) ∧
      Good K (cap m e b j) ∧
      (∀ p x, lift p (a.i j) H (cut p (a.i m) x) = lift p (a.i m) U x) ∧
      (∀ p x, lift p (a.i j) H (x - cut p (a.i m) x) =
        lift p (a.i j) K (x - cut p (a.i m) x)) := by
  induction j, hj using Nat.le_induction with
  | base =>
    refine ⟨diag (g.r m).e U V 0,diag (g.r m).e V V 0,?_⟩
    simp only [debt,sub_self,zero_mul,add_zero,cap,if_true]
    refine ⟨h.phys,h.aux,diag_good _ h.bound h.bound (zero_good h.nonneg),
      fun p => (g.r m).lift_old p U V 0,?_⟩
    intro p x
    apply (g.r m).lift_head
    rw [map_sub,map_sub,lift_cut,lift_cut,sub_self,sub_self]
  | succ j hj ih =>
    obtain ⟨H,K,ht,ha,hk,old,rest⟩ := ih
    let r := g.r j
    let F := poly s c (g.L j)
    have low (k : ℕ) (hk' : k ∈ s) := (h.deg k hk').trans_le (a.grow hj)
    have hs : s ⊆ range (a.d j) := fun k h₀ => mem_range.mpr (low k h₀)
    have hζ := sub_nonneg.mpr (a.dec (Nat.le_succ j))
    have hf : Good F (2*e) :=
      poly_good s c _ (fun k h₀ => g.shift j k (h.pos k h₀) (low k h₀)) h.mass
    refine ⟨diag r.e H K F,diag r.e K K F,?_⟩
    rw [debt_next,cap_next _ _ _ _ hj]
    have hk' : Good K (max (cap m e b j) (2*e)) := Bound.mono hk (le_max_left _ _)
    refine ⟨compare_step _ hζ (h.debt_nonneg j hj) hs h.mass (g.low j) ht ha,
      compare_step _ hζ (h.debt_nonneg j hj) hs h.mass (g.aux j) ha ha,
      diag_good _ hk' hk' (Bound.mono hf (le_max_right _ _)),?_,?_⟩
    · intro p x
      have eq := r.lift_old p H K F (cut p (a.i m) x)
      rw [(cut_nested p _ _ (a.nested (show m ≤ j by omega)) x).2,old] at eq
      exact eq
    intro p x
    exact r.lift_head p H K K F _ (rest p x)

#print axioms debt_next
#print axioms cap_next
#print axioms Fit.pos_cost
#print axioms Fit.debt_nonneg
#print axioms Fit.cap_nonneg
#print axioms Fit.comparison
end OrbitSeq.Windows.Copies
