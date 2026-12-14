import OrbitGaugeResult
import OrbitSeqStep

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open OrbitSeq OrbitField Module Finset
variable {X Y Z J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)} {H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)}
    {a : ℂ} {ha : a ≠ 0} {e : ((X ⊕ X) ⊕ Z) ≃ Y}
    {F : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ)} {D D' : (Bool → Op X) → Op Y}
    {d B l : ℕ} {b : Basis (J × Fin d) ℂ (X → ℂ)} {T : Op X}
    {s : Finset ℕ} {P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)}
    {W W' : Op Y} {A R ε δ : ℝ}

def Matches (e : ((X ⊕ X) ⊕ Z) ≃ Y) (l : ℕ) (W W' : Op Y)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) (U : Act X) (ε : ℝ) : Prop :=
  let V := G.conj U.toLinearMap
  ∃ (s : Finset ℕ) (c : ℕ → ℂ), (∀ k ∈ s, 0 < k ∧ k < l) ∧
    (∑ k ∈ s, ‖c k‖) ≤ ε ∧
    Good (poly s c W - diag e U.toLinearMap V 0) ε ∧
    Good (poly s c W' - diag e V V 0) ε

theorem Lift.matches (h : Lift b T B s P W W' D D' δ) (w : Wiring e G ha H F D D')
    (hs : ∀ k ∈ s, 0 < k ∧ k < l) (hA : 0 ≤ A)
    (pay : Fintype.card X * A * δ ≤ ε) {U : (X → ℂ) → Act X} (hu : Box b T B U A R)
    (x : X → ℂ) : Matches e l W W' G (U x) ε := by
  let f := fun _ : Bool => U x
  obtain ⟨hc,hp,hq⟩ := h.errors f (fun _ => hu.band x) hA (fun _ => hu.tiny.1 x)
  refine ⟨s,P (raw f),hs,hc.trans pay,?_,?_⟩
  · rw [← w.equal]
    exact Bound.mono hp pay
  rw [← w.equal']
  exact Bound.mono hq pay

omit [DecidableEq X] in
theorem Matches.mono {U : Act X} (h : Matches e l W W' G U δ) (le : δ ≤ ε) :
    Matches e l W W' G U ε := by
  obtain ⟨s,c,hs,hc,hp,hq⟩ := h
  exact ⟨s,c,hs,hc.trans le,Bound.mono hp le,Bound.mono hq le⟩

#print axioms Lift.matches
#print axioms Matches.mono
#check @Lift.matches
end OrbitRows.Splice.Geo.Carry
