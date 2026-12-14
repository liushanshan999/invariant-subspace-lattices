import OrbitAssemblyShape

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Assembly
open OrbitSeq Build OrbitInsert Module Finset
variable {J X Y Z : Type} {d B : ℕ}

def valid (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X) (B : ℕ)
    [Fintype X] [DecidableEq X] (x : Bool → Op X) (N : ℝ) : Prop :=
  Admissible b T (Ico B d) x ∧ 0 ≤ N ∧ ∀ j, Good (x j) N

def Subtracts (V : (Bool → Op X) → Op Y) : Prop := ∀ f g, V (f-g) = V f - V g

theorem Subtracts.append {V : (Bool → Op X) → Op Y} (h : Subtracts V) (Z : Type) :
    Subtracts (fun f => paired (V f) (0 : Op Z)) := by
  intro f g
  simp only [h f g,paired_sub,sub_self]

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] {b : Basis (J × Fin d) ℂ (X → ℂ)}
    {T A : Op X} {put : (X → ℂ) →ₗ[ℂ] (Y → ℂ)}
    {D D' : Op Y} {L : Op Z} {C C' : Op (Y ⊕ Z)}
    {α ω : ℂ} {r ζ δ : ℝ} {S : Finset ℕ} {k t : ℕ}
    {P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)} {V V' : (Bool → Op X) → Op Y}

/-- Extract a common linear lift without making separate choices of
interpolating coefficients in the physical and auxiliary coordinates. -/
theorem lift (hd : 0 ≤ δ) (hv : Subtracts V) (hv' : Subtracts V')
    (phys : Growth.Outcome d t k T put D L C α ω r ζ δ S (valid b T B) P V)
    (aux : Growth.Outcome d t k A put D' L C' α ω r ζ δ S (valid b T B) P V') :
    Carry.Lift b T B S P C C' (fun f => paired (V f) 0) (fun f => paired (V' f) 0) δ := by
  refine ⟨hd,hv.append Z,hv'.append Z,?_⟩
  intro f hf M hm hu
  have good : valid b T B f M := ⟨hf,hm,hu⟩
  obtain ⟨cost,err⟩ := phys.2.2.2.2.2 f M good
  exact ⟨cost.trans (mul_le_mul_of_nonneg_left (by linarith only [hd]) hm),err,
    (aux.2.2.2.2.2 f M good).2⟩

/-- One finite chart with precisely the diagonal decomposition and
old-coordinate embedding required by the tower. -/
structure Chart {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : ((X ⊕ X) ⊕ Z) ≃ Y) (T A : Op X) (L : Op Z) (C : Op Y)
    (d t k : ℕ) (α ω : ℂ) (r ζ : ℝ) : Prop where
  nil : C^t = 0
  good : Good C (r+ζ)
  low : Stable C (diag e T A L) d ζ
  high : Good (C^k) 20
  affine : Bound (fun i : X => (C^k) (Carry.oldAt e (unitCol i)) -
    Carry.oldAt e (α • unitCol i + ω • T (unitCol i))) ζ

theorem chart {Q U : Type} {ok : Q → ℝ → Prop} {a : Q → ℕ → ℂ} {F : Q → Op Y}
    (e : ((X ⊕ X) ⊕ U) ≃ Y ⊕ Z) (R : Op U)
    (eq : diag e T A R = paired D L)
    (head : ∀ x, includeOld Y Z (put x) = Carry.oldAt e x)
    (h : Growth.Outcome d t k T put D L C α ω r ζ δ S ok a F) :
    Chart e T A R C d t k α ω r ζ := by
  obtain ⟨nil,good,stable,big,aff,_⟩ := h
  refine ⟨nil,good,eq.symm ▸ stable,big,?_⟩
  simp only [head] at aff
  exact aff

#print axioms Subtracts.append
#print axioms lift
#print axioms chart
end OrbitRows.Splice.Geo.Assembly
