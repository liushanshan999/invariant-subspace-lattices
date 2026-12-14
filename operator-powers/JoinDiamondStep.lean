import JoinInitial
import JoinRepeat

set_option autoImplicit false
noncomputable section
namespace JoinDiamondStep
open JoinInitial JoinSlots JoinLayer JoinColourLift JoinEnds

theorem sizes : Fintype.card Colour = 4 ∧ B Colour = 8 ∧
    Module.finrank ℂ (Ambient Colour 9) = 40 := by
  have hc : Fintype.card Colour = 4 := by decide
  refine ⟨hc,by decide,?_⟩
  have h : Module.finrank ℂ (Slots ℂ 9) = 10 := by simp
  rw [(WithLp.linearEquiv 2 ℂ (Colour → Slots ℂ 9)).finrank_eq,
    Module.finrank_pi_fintype]
  simp [hc,h]

/-- No finite layer or interpolation data are assumed. This is the first testing step,
    before adding the columns that will implement the nontrivial joins. -/
theorem first_step {γ δ : ℝ} (hg : 0 < γ) (hd : 0 < δ) :
    ∃ p : Layer (fun _ : Colour => Slots ℂ 9) (Ambient Colour 9) 10, ‖p.S‖ ≤ 1/8 ∧
      ∃ n : ℕ, ∃ W : Colour → Slots (Slots ℂ 9) n →L[ℂ] Slots (Slots ℂ 9) n,
      ∃ h : p.Lifted W γ δ, 208 ≤ 10*(n+1) ∧ h.next.S^(10*(n+1)) = 0 ∧
        ∃ J : Finset ℕ, (∀ j ∈ J, 8 ≤ j) ∧ ∃ C : ℝ, 0 ≤ C ∧
          ∀ U, p.Allowed U → ∀ V, p.Allowed V → ∃ c : ℕ → ℂ,
            (∑ j ∈ J, ‖c j‖ * (j:ℝ)) ≤ C ∧
            h.next.Allowed (∑ j ∈ J, c j • h.next.S^j) ∧
            ‖(∑ j ∈ J, c j • h.next.S^j) - delta n U V‖ < δ := by
  letI : Nonempty Colour := ⟨⟨JoinLimit.Diamond.a,by decide⟩⟩
  obtain ⟨p,hp⟩ := diamond
  obtain ⟨n,W,h⟩ := p.extend hg hd
  obtain ⟨J,hJ,C,hC,hfit⟩ := h.reuse
  have len := h.len
  rw [sizes.2.1] at len hJ
  exact ⟨p,hp,n,W,h,len,h.next.nilpotent,J,hJ,C,hC,hfit⟩

#print axioms sizes
#print axioms first_step
#check @first_step
end JoinDiamondStep
