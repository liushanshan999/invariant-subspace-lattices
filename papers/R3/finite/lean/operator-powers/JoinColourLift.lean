import JoinCycle
import JoinSlotLift
import JoinPrice

set_option autoImplicit false
noncomputable section
namespace JoinColourLift
open JoinSlots JoinCycle JoinPrice JoinSlotLift Module

variable {ι : Type} [Fintype ι]

/-- Two distinct, nonzero nodes for each colour, all in the closed unit disc. -/
def nodes (j : ι × Bool) : ℂ := (((Fintype.equivFin (ι × Bool) j).val : ℂ) + 1)⁻¹

theorem node_facts : Function.Injective (nodes (ι := ι)) ∧
    (∀ j : ι × Bool, nodes j ≠ 0) ∧ (∀ j : ι × Bool, ‖nodes j‖ ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    apply (Fintype.equivFin (ι × Bool)).injective
    apply Fin.ext
    unfold nodes at h
    exact_mod_cast add_right_cancel (inv_injective h)
  · intro i
    apply inv_ne_zero
    exact_mod_cast Nat.succ_ne_zero (Fintype.equivFin (ι × Bool) i).val
  · intro i
    unfold nodes
    rw [norm_inv, ← Nat.cast_succ, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by simp)

variable {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
  [∀ i, FiniteDimensional ℂ (F i)] [Nonempty ι] {d : ℕ}

abbrev B (ι : Type) [Fintype ι] := Fintype.card (ι × Bool)

def idealEnds (T : ∀ i, F i →L[ℂ] F i) (n : ℕ) (I : Finset ℕ)
    (t : ℕ → ι × Bool → ℂ) (i : ι) : Slots (F i) n →L[ℂ] Slots (F i) n :=
  ∑ e ∈ I, diag ((T i)^e) (mask n (t e (i,false)) (t e (i,true)))

/-- Choose the entire extension and a single price ceiling before either endpoint is requested. -/
theorem common [DecidableEq ι] (T : ∀ i, F i →L[ℂ] F i) (b : ∀ i, F i) (hd : 0 < d)
    (hdim : ∀ i, finrank ℂ (F i) = d) (ht : ∀ i, T i ^ d = 0)
    (hb : ∀ i, (T i ^ (d-1)) (b i) ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (gap : ∀ i, ‖T i‖ + τ < 1) (I : Finset ℕ) (he : ∀ e ∈ I, B ι ≤ e) (M : ℝ) :
    ∃ n : ℕ, 0 < n ∧ 2*(d*d)+B ι ≤ d*(n+1) ∧ ∃ ε : ℝ, 0 < ε ∧
      ∃ Y₀ W : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n,
      (∀ i, Block (T i) (b i) d n (nodes (i,false)) (nodes (i,true)) τ (Y₀ i) ε (W i)) ∧
      ∃ J : Finset ℕ, (∀ j ∈ J, B ι ≤ j) ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ t : ℕ → ι × Bool → ℂ, (∀ e ∈ I, ∀ k, ‖t e k‖ ≤ M) →
          ∃ c : ℕ → ℂ, (∑ j ∈ J, ‖c j‖ * (j:ℝ)) ≤ C ∧ ∀ i,
            ‖(∑ j ∈ J, c j • (W i)^j) - idealEnds T n I t i‖ ≤
              cost (nodes (ι := ι)) I M * τ := by
  obtain ⟨inj,nz,hnode⟩ := node_facts (ι := ι)
  obtain ⟨n,hn,len,ε,hε,Y₀,W,hw⟩ := simultaneous T b hd hdim ht hb
    (fun i => nodes (i,false)) (fun i => nodes (i,true))
    (fun i => hnode _) (fun i => hnode _) hτ gap (B ι)
  refine ⟨n,hn,len,ε,hε,Y₀,W,hw,degrees I (B ι) d,degree_lower I _ d he,
    max 0 (budget (nodes (ι := ι)) ε d I M),le_max_left _ _,?_⟩
  intro t hM
  refine ⟨coefficient nodes t ε d I,(price_bound nodes t ε d I hM).trans (le_max_right _ _),?_⟩
  intro i
  have w := hw i
  letI : Nontrivial (Slots (F i) n) := ⟨_,_,w.long⟩
  have hti : ‖T i‖ ≤ 1 := by linarith only [gap i,hτ]
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  unfold B idealEnds
  rw [← evaluate]
  exact multi nodes t inj nz (i,false) (i,true) I (T i) w.strict.le
    (w.ynorm.trans (gap i).le) ((norm_x n _).trans hti) (w.znorm.trans hti)
    w.close.le w.near hd he hε' w.cycle hM

#print axioms node_facts
#print axioms common
end JoinColourLift
