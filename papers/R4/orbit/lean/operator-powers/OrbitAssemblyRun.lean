import OrbitAssemblyWireBounds

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Assembly
open Build OrbitInsert Module Finset
attribute [local instance] Growth.dockEq Growth.stepEq Growth.spaceEq tailEq newEq

theorem Size.next_gap {d m M b' : ℕ} {p : Params} {η : ℝ}
    (h : Size d (b'+1) m M p η) : b'+2 < p.next := by
  have h₁ := h.cut
  have h₂ := Nat.le_mul_of_pos_left p.c h.pos
  have h₃ := h.large.2.1
  have h₄ := h.room
  have h₅ := h.lt
  omega

variable {J K X : Type} {d m n : ℕ} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X]
    {b : Basis (J × Fin d) ℂ (X → ℂ)} {T : Op X} {ht : Extends b T}
    {G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)} {a : ℂ} {ha : a ≠ 0}
    {q : Fin m → Rule (J ⊕ K)} {α ω : ℂ} {M : ℕ}
    {r η ζ β ε C A R ε₀ : ℝ} {table : Carry.Menu b}

/-- Ordinary stages keep all old estimates and impose no new service request. -/
theorem Step.run (p₀ : Carry.Prepay table G ha n C A R ε₀)
    (t : Step b T ht G ha (lower (J ⊕ K)+1) q α ω M r η ζ p₀.δ β ε)
    (P : Finset J → Prop) (ℓ : ℝ) (wa : ‖a‖ ≤ 1) (hc : Carry.Chart G C)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (he : 0 < ε₀) :
    let B := lower (J ⊕ K)+1
    ∃ A', 0 ≤ A' ∧ Carry.Advances table P ℓ False (e J K X d B m t.p) G ha
      (H J K X d B m t.p G ha) (F b G ha K B m t.p) t.w T t.C
      (lower J) (lower (J ⊕ K)) n A R A' (2*p₀.r) ε₀ := by
  let B := lower (J ⊕ K)+1
  have hs : ∀ k ∈ t.S, lower (J ⊕ K) < k ∧ k < t.p.next :=
    fun _ hk => Finset.mem_Ico.mp (t.support hk)
  exact p₀.run (P := P) (L := ℓ) (on := False) (t := t.w) wa hc hA hR he t.lift hs
    (wire b ht G ha K B m t.p) (change G ha J K d B m t.p p₀.change)
    (readers b G ha K B m t.p p₀.endpts) t.comm (copies b ht G ha K B m t.p)
    (fun h => h.elim)

#print axioms Size.next_gap
#print axioms Step.run
end OrbitRows.Splice.Geo.Assembly
