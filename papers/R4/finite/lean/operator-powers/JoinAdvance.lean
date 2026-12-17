import JoinEven
import JoinInitial

set_option autoImplicit false
noncomputable section
namespace JoinAdvance
open JoinNode JoinLink JoinLayer JoinEven JoinBudget JoinSlots JoinSlotFrame JoinEnds
open JoinColourLift Module

variable {ι : Type} [Fintype ι] [Nonempty ι] {L : Type} [SemilatticeSup L]
  {label : ι → L} {n k : ℕ} {p : State ι k}
  {W : ∀ i, Slots (p.v.F i) n →L[ℂ] Slots (p.v.F i) n}
  {h : p.v.p.Lifted W (p.width/4) (p.r/2/4)} {η : ℝ}

private theorem grows {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : a < a*(b+1) := by
  rw [Nat.mul_succ]
  exact Nat.lt_add_of_pos_left (Nat.mul_pos ha hb)

private theorem larger (u : Node ι) (v : Node ι) (a : Pad (Slots u.K n) v.K) (hn : 0 < n) :
    finrank ℂ u.K < finrank ℂ v.K := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi : Function.Injective (u.p.inc i).toLinearMap :=
    Function.LeftInverse.injective (show Function.LeftInverse (u.p.proj i)
      (u.p.inc i).toLinearMap from u.p.same i)
  have hu : 0 < finrank ℂ u.K := by
    have hu' := LinearMap.finrank_le_finrank_of_injective hi
    rw [u.p.dim] at hu'
    exact (Nat.zero_lt_of_lt u.p.large).trans_le hu'
  have hj : Function.Injective a.j.toLinearMap := a.j.injective
  have hv := LinearMap.finrank_le_finrank_of_injective hj
  rw [JoinCycle.slots_dim n (rfl : finrank ℂ u.K = _)] at hv
  exact (grows hu hn).trans_le hv

omit [Nonempty ι] in
private theorem near (z : ChoiceAt label p h η) (hm : η ≤ p.width/4) :
    ‖z.q.p.S - z.a.lift (X n p.v.p.S)‖ ≤ p.width/2 := by
  have he : ‖z.a.lift (p.v.p.assembled W) - z.a.lift (X n p.v.p.S)‖ < p.width/4 := by
    rw [← map_sub, z.a.lift.norm_map]
    exact h.close
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z.a.lift (p.v.p.assembled W)) _).trans ?_
  linarith only [z.close,he,hm]

omit [Nonempty ι] in
private theorem pairing (z : ChoiceAt label p h η) (U V : p.v.K →L[ℂ] p.v.K)
    (x y : z.q.K) :
    JoinLimit.score (z.a.lift (delta n U V)) x y =
      (JoinLimit.score U (left n (z.a.out x)) (left n (z.a.out y)) +
        JoinLimit.score V (right n (z.a.out x)) (right n (z.a.out y)))/2 := by
  simp only [JoinLimit.score,z.a.inner,JoinSlotFrame.pairing h.many,
    Complex.div_ofNat_re,Complex.add_re]

omit [Nonempty ι] in
private theorem finish (z : ChoiceAt label p h η) (hm : η ≤ p.width/4)
    {w : ℝ} (hw : 0 < w) (hsmall : w ≤ p.width/2) (hu : w ≤ tol (k+1))
    (hs : (z.q.d:ℝ) * w ≤ tol (k+1) ^ z.q.d)
    (hf : Fit p.v z.q ((left n).comp z.a.out) ((right n).comp z.a.out)
      (p.r-z.r) w (tol (k+1)))
    (hi : finrank ℂ p.v.K < finrank ℂ z.q.K) :
    ∃ q : State ι (k+1), Nonempty (Link label k p q) := by
  let q : State ι (k+1) := ⟨z.q,z.r,w,z.pos,hw,hu,hs⟩
  refine ⟨q,⟨⟨z.a.j.comp (embed h.many),z.a.lift.comp (JoinNode.replicate p.v.K n),
    (left n).comp z.a.out,(right n).comp z.a.out,
    (grows (Nat.zero_lt_of_lt p.v.p.large) h.many).trans_le z.size,hi,
    ?_,?_,?_,?_,?_,?_,z.geom,hf,z.probe,z.pairs⟩⟩⟩
  · intro U x
    change z.a.lift (JoinNode.replicate p.v.K n U) (z.a.j (embed h.many x)) =
      z.a.j (embed h.many (U x))
    rw [z.a.act,replicate_act]
  · intro U V
    change z.a.lift (JoinNode.replicate p.v.K n (U*V)) =
      z.a.lift (JoinNode.replicate p.v.K n U) * z.a.lift (JoinNode.replicate p.v.K n V)
    rw [replicate_mul,z.a.mul]
  · exact (near z hm).trans (show p.width/2 ≤ p.width - w by linarith only [hsmall])
  · intro x
    change left n (z.a.out (z.a.j (embed h.many x))) = x ∧
      right n (z.a.out (z.a.j (embed h.many x))) = x
    rw [z.a.fixed,left_embed,right_embed]
    exact ⟨rfl,rfl⟩
  · intro x
    exact (energy h.many (z.a.out x)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (z.a.small x) 2) (by norm_num))
  · change z.r ≤ p.r
    linarith only [p.hr,z.dec]

theorem advance [Finite L] (label : ι → L) (k : ℕ) (p : State ι k) :
    ∃ q : State ι (k+1), Nonempty (Link label k p q) := by
  have hd := half_pos p.hr
  have hg : 0 < p.width/4 := div_pos p.hw (by norm_num)
  obtain ⟨n,W,h⟩ := p.v.p.extend hg (show 0 < p.r/2/4 from div_pos hd (by norm_num))
  obtain ⟨η,hη,J,hJ,C,_,fit⟩ := JoinStable.reuse h hd
  obtain ⟨z⟩ := JoinEven.choose label p h (lt_min hη hg)
  obtain ⟨w,hw,hsmall,hu,hs,hc⟩ := shrink (k+1) z.q.d C p.hw
  refine finish z (min_le_right _ _) hw hsmall hu hs ?_ (larger p.v z.q z.a h.many)
  intro U hU V hV
  obtain ⟨c,hc',hb,he⟩ := fit z.a.lift z.a.mul z.q.p
    (z.close.trans_le (min_le_left _ _)) U hU V hV
  refine ⟨z.a.lift (delta n U V),pairing z U V,J,c,
    fun j hj => Fintype.card_pos.trans_le (hJ j hj),
    (mul_le_mul_of_nonneg_right hc' hw.le).trans hc,hb,?_⟩
  rw [norm_sub_rev]
  exact he.le.trans z.dec

theorem path [Finite L] (label : ι → L) : Nonempty (Path label) := by
  obtain ⟨l,hl⟩ := JoinInitial.initial ι (B ι + 1) (by omega)
  let v : Node ι := {
    K := JoinInitial.Ambient ι (B ι + 1)
    F := fun _ => Slots ℂ (B ι + 1)
    d := (B ι + 1) + 1
    p := l }
  obtain ⟨w,hw,hle,hu,hs,_⟩ := shrink 0 v.d 0 zero_lt_one
  exact iterate label ⟨v,1,w,zero_lt_one,hw,hu,hs⟩
    (show ‖l.S‖ + w < 1 by linarith only [hl,hle]) (advance label)

#print axioms advance
#print axioms path
#check @path
end JoinAdvance
