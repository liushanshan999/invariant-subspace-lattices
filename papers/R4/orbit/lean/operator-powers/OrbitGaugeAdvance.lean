import OrbitGaugeMenu

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open OrbitSeq OrbitField Module Finset
variable {X Y Z J K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {d l : ℕ} {b : Basis (J × Fin d) ℂ (X → ℂ)}

/-- A uniform step for every admissible old field. A deposit is only
required on writing levels; continuation and fitting are unconditional. -/
structure Advances (table : Menu b) (P : Finset J → Prop) (L : ℝ) (on : Prop)
    (e : ((X ⊕ X) ⊕ Z) ≃ Y) (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ))
    {a : ℂ} (ha : a ≠ 0) (H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ))
    (F : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ))
    (t : Basis (K × Fin l) ℂ (Y → ℂ)) (T : Op X) (W : Op Y)
    (B B' n : ℕ) (A R A' R' ε : ℝ) : Prop where
  fit : ∀ U, Box b T B U A R → ∀ x, Matches e l W (H.conj W) G (U x) ε
  carry : ∀ U, Box b T B U A R → ∀ (p : Scale) (v : X → ℂ),
    ∃ V, Box t W B' V A' R' ∧ Meets p n H V (ideal e G ha F U v (fun _ => 0)) ε ∧
      ∀ M, 0 ≤ M → Aux G U M → Aux H V (M+ε)
  deposit : on → ∀ U, Box b T B U A R → ∀ j v, (j,v) ∈ table.items →
    ∀ (p : Scale) (w : ℝ), ‖w‖ ≤ 1 → ∀ g, Signal b P j L g →
      ∃ V, Box t W B' V A' R' ∧ Meets p n H V (ideal e G ha F U v (charge w g)) ε

variable {G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)} {H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)}
    {a : ℂ} {ha : a ≠ 0} {e : ((X ⊕ X) ⊕ Z) ≃ Y}
    {F : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ)} {D D' : (Bool → Op X) → Op Y}
    {table : Menu b} {P : Finset J → Prop} {on : Prop} {t : Basis (K × Fin l) ℂ (Y → ℂ)}
    {T : Op X} {W W' : Op Y} {B B' n : ℕ} {s : Finset ℕ}
    {Q : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)} {A R C C' L M N r u ε δ : ℝ}

omit [DecidableEq Y] [Fintype Y] in
theorem conj_eq (comm : ∀ x, H (W x) = W' (H x)) : H.conj W = W' := by
  apply LinearMap.ext
  intro y
  rw [LinearEquiv.conj_apply_apply,comm,H.apply_symm_apply]

theorem Lift.advance (h : Lift b T B s Q W W' D D' δ)
    (hs : ∀ k ∈ s, B' < k ∧ k < l) (w : Wiring e G ha H F D D')
    (wa : ‖a‖ ≤ 1) (hc : Chart G C) (hc' : Chart H C') (hf : Readers F u)
    (comm : ∀ x, H (W x) = W' (H x)) (copy : Copies G H.toLinearMap D D')
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hm : 0 ≤ M) (hv : ∀ j v, (j,v) ∈ table.items → ‖v‖ ≤ M)
    (hr : 0 < r) (hn : (n:ℝ)+2 ≤ r) (pay : C'/r * ceiling X C A R M ≤ ε/3)
    (he : 0 < ε) (fees : Fees X A u C' r δ (ε/3)) (hnn : 0 ≤ N)
    (srv : on → Serves table P L e G ha H F t W B' r (ε/3) N) :
    ∃ A', 0 ≤ A' ∧ Advances table P L on e G ha H F t T W B B' n A R A' (2*r) ε := by
  have sub : s ⊆ Ico B' l := fun k hk => mem_Ico.mpr ⟨(hs k hk).1.le,(hs k hk).2⟩
  have nn := nextCost_nonneg s Q W hA hf.1 hr
  refine ⟨nextCost s Q W A u r + N,add_nonneg nn hnn,?_,?_,?_⟩
  · intro U hu x
    rw [conj_eq comm]
    exact h.matches w (fun k hk => ⟨Nat.zero_lt_of_lt (hs k hk).1,(hs k hk).2⟩) hA
      (fees.coeff.trans (by linarith)) hu x
  · intro U hu p v
    obtain ⟨box,err,aux⟩ := h.extend t sub hc' hf comm copy hr hA fees p hu
    refine ⟨_,box.mono (le_add_of_nonneg_right hnn),?_,?_⟩
    · rw [w.free U v,← w.free U 0]
      apply w.finish wa hc hc' hu hA hR hr hn pay he (δ := ε/3) (by linarith)
        (by rwa [norm_zero]) (fun _ => by simp)
      rwa [w.free]
    intro m hm' haux x
    exact Bound.mono (aux m hm' haux x) (by linarith)
  intro active U hu j v hit p k hk g hg
  obtain ⟨box,err,_⟩ := h.extend t sub hc' hf comm copy hr hA fees p hu
  obtain ⟨V,bv,rem⟩ := srv active j v hit p k hk g hg
  exact ⟨_,box.add bv nn hnn,w.finish wa hc hc' hu hA hR hr hn pay he le_rfl
    (hv j v hit) (charge_le hk g) (w.insert err rem)⟩

#print axioms conj_eq
#print axioms Lift.advance
#check @Lift.advance
end OrbitRows.Splice.Geo.Carry
