import JoinLink
import JoinRead
import JoinGlobal

set_option autoImplicit false
noncomputable section
namespace JoinFrame
open JoinLimit JoinRead JoinWindow Filter Topology
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] {L : Type} [SemilatticeSup L] {label : ι → L}
  (p : JoinLink.Path label) (e : ∀ n, (p.s n).v.K →ₗᵢ[ℂ] H)
  (E : JoinGlobal.Family (fun n => (p.s n).v.K) e (fun n => (p.edge n).R))
  (compat : ∀ n x, e (n+1) ((p.edge n).j x) = e n x)
  (dense : ∀ x : H, ∃ u : ℕ → H, (∀ n, u n ∈ LinearMap.range (e n).toLinearMap) ∧
    Tendsto u atTop (𝓝 x))

private def ball (n : ℕ) : Set Op :=
  {A | ∃ U, (p.s n).v.p.Allowed U ∧ E.ext n U = A}

private theorem zero (n : ℕ) : 0 ∈ ball p e E n := by
  refine ⟨0,⟨by simp,fun _ _ => 0,?_⟩,map_zero _⟩
  intro i x
  simp

private theorem score_ext (n : ℕ) (U : (p.s n).v.K →L[ℂ] (p.s n).v.K)
    (x y : (p.s n).v.K) : score (E.ext n U) (e n x) (e n y) = score U x y := by
  rw [score,E.act,(e n).inner_map_map]
  rfl

include compat dense in
private def frame : Frame where
  K n := LinearMap.range (e n).toLinearMap
  inc := by
    refine monotone_nat_of_le_succ fun n => ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨_,compat n x⟩
  dense := dense
  W := ball p e E
  zero := zero p e E
  unit := by
    rintro n _ ⟨U,hU,rfl⟩
    rw [(E.ext n).norm_map]
    exact hU.1
  left n := send (e (n+1)) (e n) (p.edge n).l
  right n := send (e (n+1)) (e n) (p.edge n).t
  slots := by
    rintro n _ ⟨x,rfl⟩
    change send _ _ _ (e (n+1) x) ∈ _ ∧ send _ _ _ (e (n+1) x) ∈ _ ∧
      ‖send _ _ _ (e (n+1) x)‖^2 + ‖send _ _ _ (e (n+1) x)‖^2 ≤ 2 * ‖e (n+1) x‖^2
    rw [send_act,send_act,(e n).norm_map,(e n).norm_map,(e (n+1)).norm_map]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,(p.edge n).energy x⟩
  fix := by
    rintro n _ ⟨x,rfl⟩
    change send _ _ _ (e n x) = e n x ∧ send _ _ _ (e n x) = e n x
    have left := send_act (e (n+1)) (e n) (p.edge n).l ((p.edge n).j x)
    have right := send_act (e (n+1)) (e n) (p.edge n).t ((p.edge n).j x)
    rw [compat,((p.edge n).fixed x).1] at left
    rw [compat,((p.edge n).fixed x).2] at right
    exact ⟨left,right⟩
  rem n := (p.s n).r
  pos n := (p.s n).hr.le
  dec := antitone_nat_of_succ_le fun n => (p.edge n).dec
  tol := JoinBudget.tol
  tends := JoinBudget.tol_zero

variable (s : Stages) (hs : ∀ n, s.S n = E.ext n (p.s n).v.p.S)
  (hw : ∀ n, s.width n = (p.s n).width)

include hs hw in
private theorem split : SplitNorm s (frame p e E compat dense) := by
  rintro n _ ⟨U,hU,rfl⟩ _ ⟨V,hV,rfl⟩
  obtain ⟨D,hd,J,c,hJ,hc,hball,herr⟩ := (p.edge n).fit U hU V hV
  let P := ∑ j ∈ J, c j • (p.s (n+1)).v.p.S^j
  refine ⟨E.ext (n+1) D,?_,E.ext (n+1) P,⟨P,hball,rfl⟩,⟨J,c,?_,?_⟩,?_⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    change score _ (e (n+1) x) (e (n+1) y) =
      (score _ (send (e (n+1)) (e n) (p.edge n).l (e (n+1) x))
        (send (e (n+1)) (e n) (p.edge n).l (e (n+1) y)) +
      score _ (send (e (n+1)) (e n) (p.edge n).t (e (n+1) x))
        (send (e (n+1)) (e n) (p.edge n).t (e (n+1) y)))/2
    simp only [send_act,score_ext p e E,hd]
  · rw [hs]
    exact JoinStable.transport _ (E.mul (n+1)) _ J hJ c
  · rw [hw]
    exact hc
  · rw [← map_sub,(E.ext (n+1)).norm_map]
    exact herr

variable [OrderBot L] (g : Colours L s)
  (col : ∀ n i, g.A n (label i) = (colour (p.s n).v.p i).map (e n).toLinearMap)

include col in
private theorem detect (k : ℕ) (hk : k % 2 = 0) :
    JoinObserve.Observed g (frame p e E compat dense) k := by
  obtain ⟨μ,hm,hμ,localScore⟩ := (p.edge k).probe hk
  refine ⟨μ,hm,hμ,?_⟩
  rintro ⟨_,_⟩ ⟨⟨x,rfl⟩,⟨y,rfl⟩,hz,a,ha⟩
  have bound : ‖(x,y)‖ ≤ (k:ℝ)+1 := by
    change ‖(e (k+1) x,e (k+1) y)‖ ≤ _ at hz
    simpa only [Prod.norm_def,(e (k+1)).norm_map] using hz
  have safe : ∀ b, ¬ test (p.s k).v.p (JoinNode.below label) a b →
      JoinBudget.tol k ≤ dist ((p.edge k).l x,(p.edge k).t y) b := by
    rintro ⟨u,v⟩ bad
    have hb := ha (e k u,e k v) (fun ok => bad
      (JoinObserve.pull (p.s k).v.p label (e k) (col k) a u v ok))
    change JoinBudget.tol k ≤ dist (send (e (k+1)) (e k) (p.edge k).l (e (k+1) x),
      send (e (k+1)) (e k) (p.edge k).t (e (k+1) y)) (e k u,e k v) at hb
    simpa only [send_act,Prod.dist_eq,(e k).isometry.dist_eq] using hb
  obtain ⟨A,hA,hpos⟩ := localScore (x,y) bound a safe
  refine ⟨E.ext (k+1) A,⟨A,hA,rfl⟩,?_⟩
  change μ ≤ score _ (e (k+1) x) (e (k+1) y)
  rw [score_ext p e E]
  exact hpos

include compat dense hs hw col in
theorem realize : ∃ f : Frame, (∀ n, f.K n = LinearMap.range (e n).toLinearMap) ∧
    SplitNorm s f ∧ Checks g f := by
  refine ⟨frame p e E compat dense,fun _ => rfl,split p e E compat dense s hs hw,
    JoinObserve.checks fun n => ?_⟩
  exact ⟨2*n,by omega,detect p e E compat dense s g col _ (by omega)⟩

#print axioms realize
#check @realize
end JoinFrame
