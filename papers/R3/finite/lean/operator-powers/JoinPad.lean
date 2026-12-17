import JoinGeometry
import JoinNode

set_option autoImplicit false
noncomputable section
namespace JoinPad
open JoinGeometry JoinCopies JoinGraph JoinNode JoinWindow JoinSmallCopy
open scoped InnerProductSpace
variable {ι : Type} [Fintype ι] {L : Type} [SemilatticeSup L]
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {d : ℕ}

def padding : Pad K (Ambient K ι d) where
  j := incl
  out := by
    letI : FiniteDimensional ℂ (Ambient K ι d) := JoinGraph.finite
    exact LinearMap.toContinuousLinearMap
      { toFun := fun z => z.fst
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  small z := WithLp.norm_fst_le K z
  fixed _ := rfl
  lift := zeroExtend (K := K) (E := Model d) (σ := Row ι)
  mul := zeroExtend_mul (K := K) (E := Model d) (σ := Row ι)
  act A x := block_zero A (incl x)
  inner A x y := by
    change ⟪block A (0 : Row ι → Model d →L[ℂ] Model d) x,y⟫_ℂ = ⟪A x.fst,y.fst⟫_ℂ
    rw [block_zero]
    change ⟪A x.fst,y.fst⟫_ℂ + ⟪(0 : WithLp 2 (R (Model d) (Row ι) ×
      R (Model d) (Row ι))),y.snd⟫_ℂ = _
    rw [inner_zero_left,add_zero]

variable (p : Node ι) (label : ι → L) {α β ε : ℝ}

private theorem build (r : Copies p.p label α β ε) (ha : 0 < α) (ha' : α < 1) :
    ∃ q : Node ι, p.d ≤ q.d ∧ ∃ a : Pad p.K q.K, Preserves p q label a.j β ∧
      Pairs p q label a.j ε ∧ ‖q.p.S - a.lift p.p.S‖ < 2*α := by
  classical
  letI : FiniteDimensional ℂ (Ambient p.K ι p.d) := JoinGraph.finite
  obtain ⟨l,hl,he⟩ := chain r ha ha'
  let q : Node ι := {
    K := Ambient p.K ι p.d
    F := New r
    d := width ι p.d
    p := l }
  let a : Pad p.K q.K := padding (ι := ι) (d := p.d)
  have col (i : ι) : colour q.p i = JoinGrouping.space p.p r.X r.η r.pos i := hl i
  refine ⟨q,Nat.le_add_right _ _,a,⟨?_,?_⟩,?_,he⟩
  · intro i x hx
    rw [col]
    exact JoinGrouping.old_mem p.p r.X r.η r.pos i x hx
  · intro b
    obtain ⟨hn,hf,hc⟩ := corrected r b
    let R : q.K →L[ℂ] p.K := back r b
    refine ⟨R,hn,hf,?_⟩
    have sub : cut q.p (JoinNode.below label) b ≤
        (cut p.p (JoinNode.below label) b).comap R.toLinearMap := by
      refine iSup_le fun i => iSup_le fun hi => ?_
      rw [col]
      exact fun z hz => hc i hi z hz
    exact fun _ hz => sub hz
  · intro i b c hi x hx
    rw [col,col]
    exact columns r i b c hi x hx

theorem extend {η : ℝ} (ht : 0 < η) (hb : 0 < β) (he : 0 < ε) :
    ∃ q : Node ι, p.d ≤ q.d ∧ ∃ a : Pad p.K q.K, Preserves p q label a.j β ∧
      Pairs p q label a.j ε ∧ ‖q.p.S - a.lift p.p.S‖ < η := by
  obtain ⟨α,ha,hm⟩ := exists_pos_mul_lt (lt_min ht zero_lt_one) 2
  obtain ⟨r⟩ := make p.p label ha hb he
  obtain ⟨q,hd,a,hg,hc,hq⟩ := build p label r ha (by linarith only [ha,hm.trans_le (min_le_right _ _)])
  exact ⟨q,hd,a,hg,hc,hq.trans (hm.trans_le (min_le_left _ _))⟩

#print axioms extend
#check @extend
end JoinPad
