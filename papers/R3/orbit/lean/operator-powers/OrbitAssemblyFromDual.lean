import OrbitAssemblyStep

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Assembly
open Build OrbitInsert Module Finset
attribute [local instance] Growth.dockEq Growth.stepEq Growth.spaceEq tailEq newEq

variable {J K X : Type} {d m : ℕ} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X]
    (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X) (ht : Extends b T)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)
    (B : ℕ) (q : Fin m → Rule (J ⊕ K)) (α ω : ℂ) (M : ℕ)
    {r η ζ δ β ε : ℝ}

/-- `Dual` with the fixed data of the two actual copies. -/
def Source (r η ζ δ β ε : ℝ) (c : ℕ) (ρ : ℂ)
    (S : Finset ℕ) (P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)) : Prop :=
  let f := doubleBasis b (physical G ha)
  let p : Params := ⟨c,0,0,ρ,0⟩
  let U := lead J d p
  Growth.Dual b T (G.conj T) (Growth.both b f c B) (readEnd b f c B) G.toLinearMap q
    (Growth.base J K d c B m T (G.conj T) U)
    (Growth.base J K d c B m (G.conj T) (G.conj T) U)
    (preH (d := d) (J := J) G ha K B m p)
    α ω M r η ζ δ β ε S (valid b T (lower J)) P
    (fun x => V J K X d B m p (Carry.physCopy b G ha ht x))
    (fun x => V J K X d B m p (Carry.auxCopy b G ha ht x))

theorem from_dual {c : ℕ} {ρ : ℂ}
    {S : Finset ℕ} {P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)}
    (hd : 0 < d) (hc : d+2 < c) (hb : B < c)
    (hρ : 1 < ‖ρ‖) (cap : ‖ρ‖ ≤ 1+η) (pow : ‖ρ‖^d ≤ 2)
    (hs : ∀ j ∈ S, B < j ∧ j < d*c) (hδ : 0 ≤ δ)
    (h : Source b T ht G ha B q α ω M r η ζ δ β ε c ρ S P) :
    Nonempty (Step b T ht G ha B q α ω M r η ζ δ β ε) := by
  obtain ⟨θ,hθ,cap',pow',n,k,room,div,lt,_,_,C,C',w,w',ext,ext',basis,comm,ret,phys,aux⟩ := h
  let p : Params := ⟨c,n,k,ρ,θ⟩
  have sz : Size d B m M p η := ⟨hd,hc,hb,hρ,cap,pow,hθ,cap',pow',room,div,lt⟩
  refine ⟨⟨p,sz,S,P,sz.support hs,C,C',w,w',ext,ext',basis,comm,?_,?_,?_,ret⟩⟩
  · exact chart _ _ (diagonal J K B m d p T (G.conj T)) (head b G ha K B m p) phys
  · exact chart _ _ (diagonal J K B m d p (G.conj T) (G.conj T)) (head b G ha K B m p) aux
  exact lift hδ (sub b ht G ha K B m p) (sub' b ht G ha K B m p) phys aux

#print axioms from_dual
end OrbitRows.Splice.Geo.Assembly
