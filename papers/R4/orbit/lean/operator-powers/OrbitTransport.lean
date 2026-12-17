import OrbitAcross

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Build
open Module Layout
variable {J X : Type} {n c d : ℕ}

abbrev Moving (J : Type) (d n c : ℕ) :=
  {p : Fresh J d (n+2) c // p.val.2.1.val+1 < n+2}

def forward (J : Type) (d n c : ℕ) : Moving J d n c ↪ Fresh J d (n+2) c where
  toFun p := ⟨(p.val.val.1, ⟨p.val.val.2.1.val+1,p.property⟩, p.val.val.2.2),
    fun e => Nat.succ_ne_zero _ e.1⟩
  inj' := by
    intro p q e
    apply Subtype.ext
    apply Subtype.ext
    have h := congrArg Subtype.val e
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun z => z.2.1.val) h
    have h3 := congrArg (fun z => z.2.2) h
    exact Prod.ext h1 (Prod.ext (Fin.ext (Nat.succ.inj h2)) h3)

def gain (p : Moving J d n c) : ℂ := if p.val.val.2.2.val < d then 4 else 1

variable [Fintype J] [DecidableEq J] [DecidableEq X] {g u : ℝ}
variable (b : Basis (J × Fin d) ℂ (X → ℂ)) (A B ρ : ℂ)
  (hg : 0 < g) (hr : 1 < ‖ρ‖) (hc : d+2 < c) (hu : 0 < u)

theorem standard (p : Fresh J d (n+2) c) :
    (geometric b A B ρ n hg hr hc hu).atom p.val.1 p.val.2.1.val p.val.2.2.val =
      unitCol (.inr p) := by
  rw [Layout.atom, dif_pos p.val.2.1.isLt, dif_pos p.val.2.2.isLt]
  change (padBasis b (Fresh J d (n+2) c)).reindex (labels (by omega : 0 < n+2) hc)
    (labels (by omega : 0 < n+2) hc (.inr p)) = unitCol (Sum.inr p)
  rw [Basis.reindex_apply,Equiv.symm_apply_apply,padBasis,Basis.map_apply]
  funext x
  cases x with
  | inl x =>
    change (b.prod (Pi.basisFun ℂ _) (.inr p)).1 x = _
    rw [Basis.prod_apply_inr_fst]
    simp [unitCol]
  | inr y =>
    change (b.prod (Pi.basisFun ℂ _) (.inr p)).2 y = _
    rw [Basis.prod_apply_inr_snd]
    simp [Pi.basisFun_apply,Pi.single_apply,unitCol]

theorem motion (p : Moving J d n c) :
    ((geometric b A B ρ n hg hr hc hu).Y ^ c) (unitCol (.inr p.val)) =
      gain p • unitCol (.inr (forward J d n c p)) := by
  let l := geometric b A B ρ n hg hr hc hu
  rw [← standard b A B ρ hg hr hc hu, ← standard b A B ρ hg hr hc hu]
  obtain ⟨⟨⟨a,⟨j,hj⟩,⟨i,hi⟩⟩,hp⟩,hm⟩ := p
  change ¬(j = 0 ∧ i < d) at hp
  change j+1 < n+2 at hm
  change (l.Y ^ c) (l.atom a j i) = (if i < d then (4:ℂ) else 1) • l.atom a (j+1) i
  by_cases h : i < d
  · rw [if_pos h]
    cases j with
    | zero => exact False.elim (hp ⟨rfl,h⟩)
    | succ j =>
      apply l.head_cross (fun _ => rfl) a (by omega) h
      change ((g * 4^(min (j+1) n) : ℝ) : ℂ) = ((g * 4^(min j n) : ℝ) : ℂ) * 4
      rw [min_eq_left (by omega : j+1 ≤ n), min_eq_left (by omega : j ≤ n), pow_succ,
        ← mul_assoc]
      push_cast
      rfl
  rw [if_neg h, one_smul, l.gap_cross (fun _ => rfl) a hj (not_lt.mp h) hi, if_pos hm]

variable [Fintype X]

theorem moving_bound :
    Bound (fun p : Moving J d n c =>
      ((geometric b A B ρ n hg hr hc hu).Y ^ c) (unitCol (.inr p.val))) 4 := by
  let f : Moving J d n c ↪ X ⊕ Fresh J d (n+2) c :=
    ⟨fun p => Sum.inr (forward J d n c p), Sum.inr_injective.comp (forward J d n c).injective⟩
  have h := Bound.atoms f gain (by norm_num : (0:ℝ) ≤ 4) (by
    intro p
    unfold gain
    split <;> norm_num)
  convert h using 1
  funext p x
  rw [motion b A B ρ hg hr hc hu]
  change _ = if x = Sum.inr (forward J d n c p) then gain p else 0
  simp only [Pi.smul_apply,unitCol,smul_eq_mul,mul_ite,mul_one,mul_zero]

#print axioms standard
#print axioms motion
#print axioms moving_bound
end OrbitRows.Build
