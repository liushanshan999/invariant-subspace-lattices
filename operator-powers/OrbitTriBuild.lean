import OrbitTriScale

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Build
open Module Layout
variable {J X : Type} [Fintype J] {d c : ℕ} {g u : ℝ}
    (b : Basis (J × Fin d) ℂ (X → ℂ)) (B : J → ℂ) (ρ : ℂ)
    (hg : 0 < g) (hr : 1 < ‖ρ‖) (hd : 0 < d) (hc : d+2 < c) (hu : 0 < u)

abbrev Extra (J : Type) (d c : ℕ) := Fresh J d d c

def triBasis (hd : 0 < d) (hc : d+2 < c) :=
  (padBasis b (Extra J d c)).reindex (labels hd hc)

def triRow (a : J) : Layout J (X ⊕ Extra J d c → ℂ) d c :=
  make (g:ℂ) ρ b (triangle d (B a)) (Complex.ofReal_ne_zero.mpr hg.ne') hr hd hc hu

def triOp := mix (triBasis b hd hc) (triRow b B ρ hg hr hd hc hu)

def triLead := leading (triBasis b hd hc) (triRow b B ρ hg hr hd hc hu)

def triRef := (make (g:ℂ) ρ b (triangle d 0)
  (Complex.ofReal_ne_zero.mpr hg.ne') hr hd hc hu).D

variable [DecidableEq J] [Fintype X] [DecidableEq X]

theorem tri_uniform (J : Type) [Fintype J] [DecidableEq J] {d : ℕ} (hd : 0 < d)
    (B : J → ℂ) (ρ : ℂ) (hr : 1 < ‖ρ‖) (N : ℕ)
    {L P ε : ℝ} (hl : 0 ≤ L) (hp : 0 ≤ P) (he : 0 < ε) :
    ∃ g : ℝ, ∃ hg : 0 < g, ∃ u : ℝ, ∃ hu : 0 < u, ∃ c : ℕ, ∃ hc : d+2 < c, N < c ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (b : Basis (J × Fin d) ℂ (X → ℂ)),
    let W := triOp b B ρ hg hr hd hc hu
    (∀ p, mass (triBasis b hd hc p) ≤ L ∧ price (triBasis b hd hc) p ≤ P) →
    W ^ (d*c) = 0 ∧ Good (W - triRef b ρ hg hr hd hc hu) ε ∧
      Good (W^c - triLead b B ρ hg hr hd hc hu) ε := by
  obtain ⟨η,g,u,hη,hg,hu,short,long,pg,us,uh,c,hc,hn,late⟩ := tri_scale B d N L P hr he
  refine ⟨g,hg,u,hu,c,hc,hn,?_⟩
  intro X _ _ b W hb
  let l := triRow b B ρ hg hr hd hc hu
  let v := triBasis b hd hc
  have base (a : J) : (l a).base = v := rfl
  have un (a : J) : ‖(l a).u‖ = u := (Complex.norm_real u).trans (Real.norm_of_nonneg hu.le)
  have gn (a : J) (j : ℕ) : ‖(l a).g j‖ = g :=
    (Complex.norm_real g).trans (Real.norm_of_nonneg hg.le)
  have ctrl (a : J) : (l a).Control d L (‖ρ‖^(d+1)) g g⁻¹ := by
    let s := triangle d (B a)
    refine ⟨hl,hr,le_rfl,by rw [un]; exact us,s.short,s.slope,s.diagonal,
      fun j => (gn a j).le,fun j => by rw [norm_inv,gn],?_⟩
    intro k j i
    rw [atom]
    split
    · split
      · exact (hb _).1
      · rw [mass_zero]; exact hl
    · rw [mass_zero]; exact hl
  have coeff (a : J) : ‖(l a).A‖ + ‖(l a).B‖ = ‖B a‖ := by
    change ‖(0:ℂ)‖ + ‖B a‖ = _
    rw [norm_zero,zero_add]
  have hd' (a : J) : (l a).D = triRef b ρ hg hr hd hc hu := rfl
  have pr (p) : price v p ≤ P := (hb p).2
  have head (a : J) : P * ((1+g⁻¹*(1+(‖(l a).A‖+‖(l a).B‖))) *
      (‖(l a).u‖*‖ρ‖^(d+1)*L)) ≤ η := by rw [un,coeff]; exact uh a
  refine ⟨mix_nil v l base hd,?_,?_⟩
  · refine Bound.mono (mix_step v l base ctrl hp pr hη.le head _ hd' ?_) short
    intro a
    rw [un,coeff]
    exact late a
  · exact Bound.mono (mix_long v l base ctrl hp pr head
      (fun _ => ⟨fun _ => rfl,rfl,fun _ => rfl⟩) pg) long

#print axioms tri_uniform
end OrbitRows.Build
