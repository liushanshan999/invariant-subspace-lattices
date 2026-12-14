import OrbitBankBudget
import OrbitBankWrite
import OrbitTriLift
import OrbitGeoChange

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice
open Module Build Layout OrbitInsert Finset
variable {J X Y : Type} [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y] {d c : ℕ}

def PaddedStable {U Z : Type} [Fintype U] [Fintype Z] [DecidableEq U] [DecidableEq Z]
    (W : Op U) (A : Op (U ⊕ Z)) (n : ℕ) (ε : ℝ) : Prop :=
  Stable A (paired W 0) n ε

def Transfer {U Z : Type} [Fintype U] [Fintype Z] [DecidableEq U] [DecidableEq Z]
    (W : Op U) (A : Op (U ⊕ Z)) (n : ℕ) : Prop :=
  ∀ (s : Finset ℕ) (a : ℕ → ℂ), (∀ i ∈ s, 0 < i ∧ i < n) →
    ∀ (V : Op U) (r : ℝ), 0 ≤ r → (∑ i ∈ s, ‖a i‖) ≤ r/2 →
    Good ((∑ i ∈ s, a i • W^i) - V) (r/2) →
    Good ((∑ i ∈ s, a i • A^i) - paired V 0) r

/-- Apply the common cut perturbation to the specific pair produced
by triangular interpolation. No zero-read or tail assumption is needed. -/
theorem link_made (b : Basis (J × Fin d) ℂ (X → ℂ))
    {f f' : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ)} {ρ : ℂ} {R : ℝ}
    {W W' : Op (StageIndex J Y d c)} (made : Made f f' nodes ρ R W W')
    (B : ℕ) {ε : ℝ} (he : 0 < ε) (le : ε ≤ 1) :
    let n := d*c
    let Z := Bank J n B
    let U := StageIndex J Y d c
    let F := (firstRead b f c).comp (crop U Z)
    ∃ A A' : Op (U ⊕ Z), ∃ s s' : Basis (J × Fin (Length n B)) ℂ (U ⊕ Z → ℂ),
      Extends s A ∧ Extends s' A' ∧
      Geo.PortsFit b f s ∧ Geo.PortsFit b f' s' ∧
      Geo.ChartsFit f f' s s' ∧
      (∃ G : (U ⊕ Z → ℂ) ≃ₗ[ℂ] (U ⊕ Z → ℂ),
        (∀ i, G (s i) = s' i) ∧ (∀ v, G (A v) = A' (G v))) ∧
      PaddedStable W A n ε ∧ PaddedStable W' A' n ε ∧
      Transfer W A n ∧ Transfer W' A' n ∧
      ∀ a : J, (∀ v ∈ tail s a 0, F ((A^n) v) = 0) ∧
        ∀ i : Fin d, ∃ v ∈ tail s a 0, (A^(B+2*(n-1))) v =
          includeOld U Z (includeOld Y _ (f ((a,true),i))) := by
  intro n Z U F
  obtain ⟨g,u,hg,hu,hr,hd,hc,rfl,rfl⟩ := made
  let C := fun a : J × Bool => (R:ℂ)*nodes a
  let p := rows f C ρ hg hr hd hc hu
  let q := rows f' C ρ hg hr hd hc hu
  let H := triOp f C ρ hg hr hd hc hu
  let H' := triOp f' C ρ hg hr hd hc hu
  have hp : Extends p H := flat_shift _ _ _ hd
  have hq : Extends q H' := flat_shift _ _ _ hd
  obtain ⟨t,ht,_,e,e',conj,h,h'⟩ := bank_link p q B H H' hp hq n he
  let nz := Complex.ofReal_ne_zero.mpr ht.ne'
  let w := breaks (J := J) n B
  refine ⟨_,_,_,_,e,e',Geo.ports_fit b f C ρ hg hr hd hc hu B nz,
    Geo.ports_fit b f' C ρ hg hr hd hc hu B nz,
    Geo.charts_fit f f' C ρ hg hr hd hc hu B nz,
    ⟨_,match_chain _ _ w nz _ (packed_change p q B),conj⟩,h,h',?_,?_,?_⟩
  · intro s a deg V r hr' cost old
    exact linked_poly h le hr' s a deg cost old
  · intro s a deg V r hr' cost old
    exact linked_poly h' le hr' s a deg cost old
  intro a
  rw [same_tail]
  exact writing_depth b f C ρ hg hr hd hc hu B a nz

#print axioms link_made
#check @link_made
end OrbitRows.Splice
