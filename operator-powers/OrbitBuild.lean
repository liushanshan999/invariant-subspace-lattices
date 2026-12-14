import OrbitPadding
import OrbitScale

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Build
open Module Filter

variable {J X : Type} {m d c : ℕ}

def old (d : ℕ) (t : J × Fin m × Fin c) : Prop :=
  t.2.1.val = 0 ∧ t.2.2.val < d

instance (d : ℕ) : DecidablePred (old (J := J) (m := m) (c := c) d) :=
  fun t => inferInstanceAs (Decidable (t.2.1.val = 0 ∧ t.2.2.val < d))

abbrev Fresh (J : Type) (d m c : ℕ) := {t : J × Fin m × Fin c // ¬ old d t}

def first (hm : 0 < m) (hc : d+2 < c) :
    J × Fin d ≃ {t : J × Fin m × Fin c // old d t} where
  toFun t := ⟨(t.1, ⟨0,hm⟩, ⟨t.2.val, by have := t.2.isLt; omega⟩), rfl, t.2.isLt⟩
  invFun t := (t.val.1, ⟨t.val.2.2.val, t.property.2⟩)
  left_inv _ := rfl
  right_inv t := by
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext (Fin.ext t.property.1.symm) rfl)

def labels (hm : 0 < m) (hc : d+2 < c) :
    (J × Fin d) ⊕ Fresh J d m c ≃ J × Fin m × Fin c :=
  (Equiv.sumCongr (first hm hc) (Equiv.refl _)).trans (Equiv.sumCompl (old d))

variable [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X]
variable (b : Basis (J × Fin d) ℂ (X → ℂ))

structure Shape (d : ℕ) where
  A : ℂ
  B : ℂ
  width : ℕ → ℕ
  start : width 0 = d
  short : ∀ j, width j ≤ d
  slope : ∀ j, width j ≤ width (j+1) + 1
  diagonal : ∀ j, A = 0 ∨ width j ≤ width (j+1)

def triangle (d : ℕ) (B : ℂ) : Shape d :=
  ⟨0, B, fun j => d-j, rfl, fun j => Nat.sub_le d j, fun j => by
    change d-j ≤ d-(j+1)+1
    omega,
    fun _ => Or.inl rfl⟩

def rectangle (d : ℕ) (A B : ℂ) : Shape d :=
  ⟨A, B, fun _ => d, rfl, fun _ => le_rfl, fun _ => Nat.le_succ d, fun _ => Or.inr le_rfl⟩

variable (s : Shape d) (g ρ : ℂ) (hg : g ≠ 0) (hr : 1 < ‖ρ‖)

def make (g ρ : ℂ) (b : Basis (J × Fin d) ℂ (X → ℂ)) (s : Shape d)
    (hg : g ≠ 0) (hr : 1 < ‖ρ‖) (hm : 0 < m) (hc : d+2 < c) {u : ℝ} (hu : 0 < u) :
    Layout J (X ⊕ Fresh J d m c → ℂ) m c where
  base := (padBasis b (Fresh J d m c)).reindex (labels hm hc)
  width := s.width
  room j := by have := s.short j; omega
  A := s.A
  B := s.B
  g _ := g
  u := u
  ρ := ρ
  hg _ := hg
  hu := Complex.ofReal_ne_zero.mpr hu.ne'
  hρ := norm_pos_iff.mp (zero_lt_one.trans hr)

omit [Fintype X] [DecidableEq X] [DecidableEq J] in
theorem retains (hm : 0 < m) (hc : d+2 < c) {u : ℝ} (hu : 0 < u) (a : J) (i : Fin d) :
    (make g ρ b s hg hr hm hc hu).h a 0 i.val =
      padBasis b (Fresh J d m c) (.inl (a,i)) := by
  have hi : i.val < c := i.isLt.trans (by omega)
  have hw : i.val < (make g ρ b s hg hr hm hc hu).width 0 := by
    change i.val < s.width 0
    rw [s.start]
    exact i.isLt
  rw [Layout.h,if_pos hw,Layout.atom,dif_pos hm,dif_pos hi]
  change (padBasis b (Fresh J d m c)).reindex (labels hm hc)
    (labels hm hc (Sum.inl (a,i))) = _
  rw [Basis.reindex_apply,Equiv.symm_apply_apply]

/-- Construct a nilpotent chain from the old basis, with arbitrarily
small row and column error, even when the length must be a multiple. -/
theorem construct (hm : 0 < m) (M : ℕ) (hM : 0 < M) {ε : ℝ} (he : 0 < ε) :
    ∃ u : ℝ, ∃ hu : 0 < u, ∃ c : ℕ, ∃ hc : d+2 < c, M ∣ c ∧
      let l := make g ρ b s hg hr hm hc hu
      l.Y ^ (m*c) = 0 ∧ Good (l.Y-l.D) ε := by
  obtain ⟨L,P,hL,hP,uniform⟩ := pad_uniform b
  let R := ‖ρ‖^(d+1)
  let H := 1 + ‖g⁻¹‖ * (1 + (‖s.A‖ + ‖s.B‖))
  let V := heights L (‖g‖*L) (‖s.A‖+‖s.B‖) m
  obtain ⟨u,hu,small,late⟩ := Layout.scale_then_length hr he
    (Fintype.card J * (m:ℝ)) P H R L V
  obtain ⟨c,hc,div,ok⟩ := Layout.multiple_length late d M hM
  let l := make g ρ b s hg hr hm hc hu
  have hb (j : J × Fin m × Fin c) : mass (l.base j) ≤ L ∧ price l.base j ≤ P :=
    uniform _ _ (labels hm hc) j
  have hl : 0 ≤ L := zero_le_one.trans hL
  have un : ‖l.u‖ = u := (Complex.norm_real u).trans (Real.norm_of_nonneg hu.le)
  have ctrl : l.Control d L R ‖g‖ ‖g⁻¹‖ := by
    refine ⟨hl,hr,le_rfl,by rw [un]; exact small,s.short,s.slope,s.diagonal,
      fun _ => le_rfl,fun _ => le_rfl,?_⟩
    intro a j i
    rw [Layout.atom]
    split
    · split
      · exact (hb _).1
      · rw [mass_zero]; exact hl
    · rw [mass_zero]; exact hl
  refine ⟨u,hu,c,hc,div,l.nil hm,Bound.mono (ctrl.direct
    (zero_le_one.trans hP) (fun i => (hb i).2)) ?_⟩
  rw [un, ← mul_assoc (Fintype.card J : ℝ) (m:ℝ)]
  exact ok.le

#print axioms retains
#print axioms construct
#check @construct
end OrbitRows.Build
