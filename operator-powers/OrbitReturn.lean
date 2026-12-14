import OrbitBuild

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Build
open Module Finset Layout
variable {J X : Type} {n d c : ℕ}

def position (hc : d+2 < c) (n k : ℕ) (r : (J × Fin d) ⊕ J) : Fresh J d (n+2) c :=
  ⟨(color r, ⟨min k n + 1, by omega⟩, ⟨number J d r, by
    cases r with
    | inl a => change a.2.val < c; have := a.2.isLt; omega
    | inr _ => exact (show d < c by omega)⟩),
    fun h => Nat.succ_ne_zero _ h.1⟩

def freshIndex (X J : Type) (hc : d+2 < c) (n k : ℕ) :
    ((J × Fin d) ⊕ J) ↪ X ⊕ Fresh J d (n+2) c where
  toFun r := .inr (position hc n k r)
  inj' := by
    intro a b e
    have he := congrArg Subtype.val (Sum.inr.inj e)
    have hx : color a = color b := congrArg Prod.fst he
    have hi : number J d a = number J d b :=
      congrArg (fun t => t.2.2.val) he
    cases a <;> cases b
    · exact congrArg Sum.inl (Prod.ext hx (Fin.ext hi))
    · rename_i a b
      change a.2.val = d at hi
      exact False.elim (a.2.isLt.ne hi)
    · rename_i a b
      change d = b.2.val at hi
      exact False.elim (b.2.isLt.ne hi.symm)
    · exact congrArg Sum.inr hx

variable [Fintype J] [DecidableEq J] [DecidableEq X]
variable {g u : ℝ}

/-- Use the planned geometric weights on the entire active range.
Clamping beyond the last row gives global upper and lower bounds. -/
def geometric (b : Basis (J × Fin d) ℂ (X → ℂ)) (A B ρ : ℂ)
    (n : ℕ) (hg : 0 < g) (hr : 1 < ‖ρ‖) (hc : d+2 < c) (hu : 0 < u) :
    Layout J (X ⊕ Fresh J d (n+2) c → ℂ) (n+2) c :=
  { make (g : ℂ) ρ b (rectangle d A B) (Complex.ofReal_ne_zero.mpr hg.ne') hr
      (by omega : 0 < n+2) hc hu with
    g := fun k => ((g * 4^(min k n) : ℝ) : ℂ)
    hg := fun k => Complex.ofReal_ne_zero.mpr (by positivity) }

variable (b : Basis (J × Fin d) ℂ (X → ℂ)) (A B ρ : ℂ)
  (hg : 0 < g) (hr : 1 < ‖ρ‖) (hc : d+2 < c) (hu : 0 < u)

theorem fresh (k : ℕ) (hk : k ≤ n) (r : (J × Fin d) ⊕ J) :
    (geometric b A B ρ n hg hr hc hu).atom (color r) (k+1) (number J d r) =
      unitCol (freshIndex X J hc n k r) := by
  let j := position hc n k r
  have hi : number J d r < c := j.val.2.2.isLt
  rw [Layout.atom,dif_pos (by omega),dif_pos hi]
  have idx : (color r, (⟨k+1,by omega⟩ : Fin (n+2)), (⟨number J d r,hi⟩ : Fin c)) =
      labels (by omega : 0 < n+2) hc (Sum.inr j) := by
    change _ = j.val
    exact Prod.ext rfl (Prod.ext (Fin.ext (by simp [j,position,min_eq_left hk])) rfl)
  rw [idx]
  change (padBasis b (Fresh J d (n+2) c)).reindex (labels (by omega : 0 < n+2) hc)
    (labels (by omega : 0 < n+2) hc (.inr j)) = unitCol (Sum.inr j)
  rw [Basis.reindex_apply,Equiv.symm_apply_apply,padBasis,Basis.map_apply]
  funext x
  cases x with
  | inl x =>
    change (b.prod (Pi.basisFun ℂ _) (.inr j)).1 x = _
    rw [Basis.prod_apply_inr_fst]
    simp [unitCol]
  | inr y =>
    change (b.prod (Pi.basisFun ℂ _) (.inr j)).2 y = _
    rw [Basis.prod_apply_inr_snd]
    simp [Pi.basisFun_apply,Pi.single_apply,unitCol]

variable [Fintype X]

theorem total_bound {I Z : Type} [Fintype I] [Fintype Z] {H : I → Z → ℂ} {L : ℝ}
    (hl : 0 ≤ L) (h : ∀ i, mass (H i) ≤ L) :
    Bound H (L + Fintype.card I * L) := by
  constructor
  · exact fun i => (h i).trans (le_add_of_nonneg_right (by positivity))
  intro z
  have e (i : I) : ‖H i z‖ ≤ L :=
    (single_le_sum (fun x _ => norm_nonneg (H i x)) (mem_univ z)).trans (h i)
  exact (sum_le_sum (fun i _ => e i)).trans
    (by rw [sum_const,card_univ,nsmul_eq_mul]; exact le_add_of_nonneg_left hl)

#print axioms fresh
#print axioms total_bound
end OrbitRows.Build
