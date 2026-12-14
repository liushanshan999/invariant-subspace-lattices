import JoinPad
import JoinLink

set_option autoImplicit false
noncomputable section
namespace JoinEven
open JoinNode JoinLink JoinLayer JoinWindow JoinBudget JoinSlots JoinSlotFrame JoinEnds
open scoped InnerProductSpace

private theorem exact_copy {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) {η : ℝ} (ht : 0 < η) : ‖A-A‖ < η := by
  simpa using ht

variable {ι : Type} [Fintype ι] {L : Type} [SemilatticeSup L] (label : ι → L)
  {n k : ℕ} (p : State ι k)
  {W : ∀ i, Slots (p.v.F i) n →L[ℂ] Slots (p.v.F i) n}
  (h : p.v.p.Lifted W (p.width/4) (p.r/2/4))

abbrev Center (p : State ι k) {n : ℕ}
    {W : ∀ i, Slots (p.v.F i) n →L[ℂ] Slots (p.v.F i) n}
    (h : p.v.p.Lifted W (p.width/4) (p.r/2/4)) := JoinNode.next p.v h

theorem preserve (q : Node ι) (a : Pad (Slots p.v.K n) q.K)
    (hg : Preserves (Center p h) q label a.j (β k)) :
    Preserves p.v q label (a.j.comp (embed h.many)) (β k) := by
  refine ⟨fun i x hx => hg.grow i _ (JoinSlotBack.grow h i hx),fun b => ?_⟩
  obtain ⟨R,hr,hf,hc⟩ := hg.retreat b
  let T := JoinSlotBack.back (K := p.v.K) n
  refine ⟨T.comp R,?_,?_,?_⟩
  · exact (T.opNorm_comp_le R).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (JoinSlotBack.bound h.many)).trans hr)
  · intro x
    change T (R (a.j (embed h.many x))) = x
    exact (congrArg T (hf (embed h.many x))).trans (JoinSlotBack.fixed h.many x)
  · exact fun z hz => JoinSlotBack.back_cut h (below label) b (hc z hz)

theorem pair (q : Node ι) (a : Pad (Slots p.v.K n) q.K)
    (hp : Pairs (Center p h) q label a.j (tol k)) :
    Pairs p.v q label (a.j.comp (embed h.many)) (tol k) := by
  intro i b c hi x hx
  obtain ⟨u,e,hu,hv,he⟩ := hp i b c hi _ (JoinSlotBack.grow h i hx)
  rw [embed_norm] at he
  exact ⟨u,e,hu,hv,he⟩

structure ChoiceAt (η : ℝ) where
  q : Node ι
  a : Pad (Slots p.v.K n) q.K
  r : ℝ
  pos : 0 < r
  dec : p.r/2 ≤ p.r - r
  size : p.v.d * (n+1) ≤ q.d
  close : ‖q.p.S - a.lift (p.v.p.assembled W)‖ < η
  geom : Preserves p.v q label (a.j.comp (embed h.many)) (β k)
  probe : k % 2 = 0 → Detect p.v q label k r ((left n).comp a.out) ((right n).comp a.out)
  pairs : k % 2 = 1 → Pairs p.v q label (a.j.comp (embed h.many)) (tol k)

theorem choose [Finite L] {η : ℝ} (ht : 0 < η) : Nonempty (ChoiceAt label p h η) := by
  by_cases hk : k % 2 = 0
  · obtain ⟨r,hr,hd,μ,hm,he,hit⟩ := scheduled p.v.p (below label) h k p.hr
    let q := Center p h
    let a := trivialPad (Slots p.v.K n)
    have hg : Preserves q q label a.j (β k) := by
      refine ⟨fun _ _ hx => hx,fun _ => ⟨ContinuousLinearMap.id ℂ q.K,?_,
        fun _ => rfl,fun _ hx => hx⟩⟩
      exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun x => by simp)).trans (le_add_of_nonneg_right (beta_pos k).le)
    refine ⟨⟨q,a,r,hr,hd,le_rfl,?_,preserve label p h q a hg,?_,fun ht => by omega⟩⟩
    · exact exact_copy (p.v.p.assembled W) ht
    · exact fun _ => ⟨μ,hm,he,fun z hz b hb => hit z ⟨hz,b,hb⟩⟩
  · obtain ⟨q,hd,a,hg,hc,he⟩ := JoinPad.extend (Center p h) label ht (beta_pos k) (tol_pos k)
    exact ⟨⟨q,a,p.r/2,half_pos p.hr,by linarith,hd,he,preserve label p h q a hg,
      fun h0 => (hk h0).elim,fun _ => pair label p h q a hc⟩⟩

#print axioms preserve
#print axioms pair
#print axioms choose
#print ChoiceAt
end JoinEven
