import JoinStages
import JoinSpatial
import JoinFrame

set_option autoImplicit false
noncomputable section
namespace JoinRealize
open JoinLimit JoinSpatial

variable {L : Type} [SemilatticeSup L] [OrderBot L] [Fintype L] [DecidableEq L]
  (p : JoinLink.Path (Subtype.val : Idx L → L))

include p in
theorem assemble : Nonempty (LocalData L) := by
  obtain ⟨e,E,hj,hd,s,hs,hw⟩ := JoinStages.realize p
  obtain ⟨g,hg,col⟩ := JoinSpatial.realize (fun n => (p.s n).v) (fun n => (p.edge n).j)
    e hj (fun n => (p.edge n).rise) (fun n => (p.edge n).geom)
    (fun m => ⟨2*m+1,by omega,(p.edge (2*m+1)).pair (by omega)⟩)
  have stable : ∀ n i, Invariant (s.S n) (g.A n i) := by
    intro n i
    by_cases hi : i = ⊥
    · rw [hi,g.bot]
      intro x hx
      change x = 0 at hx
      rw [hx,map_zero]
      exact Submodule.zero_mem _
    let t : Idx L := ⟨i,hi⟩
    rw [col n t,hs]
    rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    refine ⟨(p.s n).v.p.inc t ((p.s n).v.p.T t z),⟨_,rfl⟩,?_⟩
    change e n ((p.s n).v.p.inc t ((p.s n).v.p.T t z)) =
      E.ext n (p.s n).v.p.S (e n ((p.s n).v.p.inc t z))
    rw [E.act,(p.s n).v.p.act]
  obtain ⟨f,hf,split,test⟩ := JoinFrame.realize p e E hj hd s hs hw (g.colours s stable) col
  refine ⟨⟨s,g,stable,f,funext (fun n => (hf n).trans (hg n).symm),?_,
    splits_of_norm split,test⟩⟩
  intro n
  rw [hf]
  infer_instance

#print axioms assemble
#check @assemble
end JoinRealize
