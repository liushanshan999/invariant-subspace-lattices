import JoinLayer
import JoinNormalize

set_option autoImplicit false
noncomputable section
namespace JoinLayer
open JoinSlots JoinGlue JoinColourLift JoinEnds JoinCycle JoinSlotLift

variable {ι : Type} [Fintype ι] {F : ι → Type}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] {d n : ℕ}

theorem small_parameters {s γ δ : ℝ} (hs : s < 1) (hg : 0 < γ) (hd : 0 < δ)
    (a b : ℝ) : ∃ τ : ℝ, 0 < τ ∧ s + τ < 1 ∧ a * τ < γ ∧
      s + a * τ < 1 ∧ a * (b * τ) < δ/2 := by
  let m := min (min (1-s) γ) (δ/2)
  have hm : 0 < m := by unfold m; exact lt_min (lt_min (by linarith) hg) (by positivity)
  obtain ⟨τ,hτ,h⟩ := exists_pos_mul_lt hm (max 1 (max a (a*b)))
  have h1 := (mul_le_mul_of_nonneg_right (le_max_left 1 (max a (a*b))) hτ.le).trans_lt h
  rw [one_mul] at h1
  have h2 := (mul_le_mul_of_nonneg_right (le_max_right 1 (max a (a*b))) hτ.le).trans_lt h
  have h3 := (mul_le_mul_of_nonneg_right (le_max_left a (a*b)) hτ.le).trans_lt h2
  have h4 := (mul_le_mul_of_nonneg_right (le_max_right a (a*b)) hτ.le).trans_lt h2
  have s1 : m ≤ 1-s := (min_le_left _ _).trans (min_le_left _ _)
  have s2 : m ≤ γ := (min_le_left _ _).trans (min_le_right _ _)
  exact ⟨τ,hτ,by linarith only [h1,s1],h3.trans_le s2,by linarith only [h3,s1],
    by rw [← mul_assoc]; exact h4.trans_le (min_le_right _ _)⟩

namespace Layer
variable (p : Layer F K d)

def assembled (W : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n) := glue p.inc p.proj W

structure Lifted (W : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n) (γ δ : ℝ) : Prop where
  many : 0 < n
  len : 2*(d*d)+B ι ≤ d*(n+1)
  chain : ∃ τ ε : ℝ, 0 < τ ∧ 0 < ε ∧ ∃ Y₀ : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n,
    ∀ i, Block (p.T i) (p.b i) d n (nodes (i,false)) (nodes (i,true)) τ (Y₀ i) ε (W i)
  strict : ‖p.assembled W‖ < 1
  close : ‖p.assembled W - X n p.S‖ < γ
  fit : ∃ J : Finset ℕ, (∀ j ∈ J, B ι ≤ j) ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ U, p.Allowed U → ∀ V, p.Allowed V → ∃ c : ℕ → ℂ,
      (∑ j ∈ J, ‖c j‖ * (j:ℝ)) ≤ C ∧
      ‖∑ j ∈ J, c j • (p.assembled W)^j‖ ≤ 1 ∧
      ‖(∑ j ∈ J, c j • (p.assembled W)^j) - delta n U V‖ < δ

variable [Nonempty ι] [∀ i, FiniteDimensional ℂ (F i)]

theorem extend {γ δ : ℝ} (hg : 0 < γ) (hd : 0 < δ) :
    ∃ n : ℕ, ∃ W : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n, p.Lifted W γ δ := by
  classical
  obtain ⟨M,_,hM⟩ := p.family_bound
  let I := powers ι d
  let P := cost (nodes (ι := ι)) I M
  obtain ⟨τ,hτ,gap,hγ,hstrict,hδ⟩ := small_parameters p.strict hg hd (factor p.inc p.proj) P
  have gaps : ∀ i, ‖p.T i‖ + τ < 1 := fun i =>
    (add_le_add_right (p.restrict_le p.S i _ (p.act i)) τ).trans_lt gap
  obtain ⟨n,hn,len,ε,hε,Y₀,W,hw,J,hJ,C,hC,fit⟩ := common p.T p.b
    (Nat.zero_lt_of_lt p.large) p.dim p.nil p.long hτ gaps I
    (fun _ h => (Finset.mem_Ico.mp h).1) M
  have clos : ‖p.assembled W - X n p.S‖ ≤ factor p.inc p.proj * τ := by
    rw [← glue_X p.inc p.proj p.total p.T p.S p.act]
    exact glue_dist _ _ _ _ fun i => (hw i).close.le
  have strict : ‖p.assembled W‖ < 1 := by
    have h := norm_add_le (p.assembled W - X n p.S) (X n p.S)
    rw [sub_add_cancel] at h
    linarith only [h,clos,norm_x n p.S,hstrict]
  refine ⟨n,W,hn,len,⟨τ,ε,hτ,hε,Y₀,hw⟩,strict,clos.trans_lt hγ,J,hJ,C,hC,?_⟩
  intro U hU V hV
  obtain ⟨a,ha,ba⟩ := hM U hU
  obtain ⟨b,hb,bb⟩ := hM V hV
  have bound : ∀ e ∈ I, ∀ k, ‖pair a b e k‖ ≤ M := by
    rintro e he ⟨i,l⟩
    cases l
    · exact ba i e he
    · exact bb i e he
  obtain ⟨c,price,err⟩ := fit (pair a b) bound
  refine JoinNormalize.normalize _ _ J c hd (delta_ball n hU.1 hV.1) price ?_
  rw [assembled, glue_poly p.inc p.proj p.total p.same p.diff, ← p.glue_ends n ha hb]
  exact (glue_dist _ _ _ _ err).trans_lt hδ

end Layer
#print axioms small_parameters
#print axioms Layer.extend
#print Layer.Lifted
#check @Layer.extend
end JoinLayer
