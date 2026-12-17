import OrbitGrowthReturn

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Growth
open Module Build OrbitInsert Finset
variable {J X U Z Q : Type} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
  [Fintype U] [DecidableEq U] [Fintype Z] [DecidableEq Z] {d e c n : ℕ}

/-- Conclusions in one chart, with the high power tested on the original
coordinates. `Q` parametrises the admissible endpoint pairs. -/
def Outcome (d e c : ℕ) (T : Op X) (put : (X → ℂ) →ₗ[ℂ] (U → ℂ))
    (D : Op U) (L : Op Z) (Y : Op (U ⊕ Z)) (A B : ℂ) (r ζ δ : ℝ)
    (S : Finset ℕ) (ok : Q → ℝ → Prop) (a : Q → ℕ → ℂ) (V : Q → Op U) : Prop :=
  Y^e = 0 ∧ Good Y (r+ζ) ∧ Stable Y (paired D L) d ζ ∧ Good (Y^c) 20 ∧
  Bound (fun i : X => (Y^c) (includeOld U Z (put (unitCol i))) -
    includeOld U Z (put (A • unitCol i + B • T (unitCol i)))) ζ ∧
  ∀ (x : Q) (M : ℝ), ok x M →
    (∑ j ∈ S, ‖a x j‖) ≤ M*(δ/16/2) ∧
    Good ((∑ j ∈ S, a x j • Y^j) - paired (V x) 0) (M*δ - ∑ j ∈ S, ‖a x j‖)

def Input (C : Op U) (δ : ℝ) (S : Finset ℕ) (ok : Q → ℝ → Prop)
    (a : Q → ℕ → ℂ) (V : Q → Op U) : Prop :=
  ∀ (x : Q) (M : ℝ), ok x M → 0 ≤ M ∧ (∑ j ∈ S, ‖a x j‖) ≤ M*(δ/16/2) ∧
    Good ((∑ j ∈ S, a x j • C^j) - V x) (M*δ/4)

theorem arrive {b : Basis (J × Fin e) ℂ (U → ℂ)} {T : Op X}
    {put : (X → ℂ) →ₗ[ℂ] (U → ℂ)} {C D : Op U} {A B ρ : ℂ} {r ζ δ σ g u : ℝ}
    {S : Finset ℕ} {ok : Q → ℝ → Prop} {a : Q → ℕ → ℂ} {V : Q → Op U}
    {hg : 0 < g} {hr : 1 < ‖ρ‖} {hc : e+2 < c} {hu : 0 < u}
    (hd : 1 < d) (de : d ≤ e) (hδ : 0 < δ) (hs : 0 ≤ σ) (le : σ+2*σ ≤ ζ)
    (hab : ‖A‖+‖B‖ ≤ 2) (old : Good D r) (small : Stable C D d σ)
    (p : X ↪ U) (hp : ∀ i, put (unitCol i) = unitCol (p i))
    (comm : ∀ x, D (put x) = put (T x)) (sub : S ⊆ range e) (src : Input C δ S ok a V)
    (hl : Good (refTail J e (n+2) c (fun _ => e) ρ) r)
    (final : Finishes b C A B ρ n hg hr hc hu σ) :
    Outcome d ((n+2)*c) c T put D (refTail J e (n+2) c (fun _ => e) ρ)
      (geometric b A B ρ n hg hr hc hu).Y A B r ζ δ S ok a V := by
  obtain ⟨_,⟨nil,_,big,aff⟩,post,_,lift⟩ := final
  have low := carry_low small post de hs (show σ+σ ≤ ζ by linarith)
  have ref := paired_good old hl
  rw [max_self] at ref
  refine ⟨nil,stable_good low hd ref,low,big,
    narrow p put hp comm (carry_affine small hd hs le hab aff),?_⟩
  intro x M hx
  obtain ⟨hm,cost,err⟩ := src x M hx
  exact ⟨cost,lift S sub (a x) (V x) M δ hm hδ cost err⟩

#print axioms arrive
end OrbitRows.Splice.Geo.Growth
