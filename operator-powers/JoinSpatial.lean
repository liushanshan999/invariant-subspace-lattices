import JoinSpatialAux
import JoinRead

set_option autoImplicit false
noncomputable section
namespace JoinSpatial
open JoinNode JoinWindow JoinLimit JoinBudget JoinRead

variable {L : Type} [SemilatticeSup L] [OrderBot L] [Fintype L] [DecidableEq L]
  (p : ℕ → Node (Idx L))
  (j : ∀ n, (p n).K →ₗᵢ[ℂ] (p (n+1)).K)
  (e : ∀ n, (p n).K →ₗᵢ[ℂ] H)
  (compat : ∀ n x, e (n+1) (j n x) = e n x)
  (rise : ∀ n, (p n).d < (p (n+1)).d)
  (grow : ∀ n, Preserves (p n) (p (n+1)) Subtype.val (j n) (β n))
  (often : ∀ m, ∃ n ≥ m, Pairs (p n) (p (n+1)) Subtype.val (j n) (tol n))

include compat grow in
theorem retract (a : L) :
    ∃ c : Cut, c.K = (fun n => LinearMap.range (e n).toLinearMap) ∧ c.M = fun n => M p e n a := by
  choose T hT hf hb using fun n => (grow n).retreat a
  refine ⟨{
    K := fun n => LinearMap.range (e n).toLinearMap
    inc := inc p j e compat
    M := fun n => M p e n a
    grow := advance p j e compat grow a
    closed := ?_
    R := fun n => send (e (n+1)) (e n) (T n)
    fix := ?_
    back := ?_
    weight := w
    pos := w_pos
    cap := w_cap
    step := fun n => step n ((send_bound _ _ _).trans (hT n))
  },rfl,rfl⟩
  · intro n
    unfold M
    exact Submodule.closed_of_finiteDimensional _
  · rintro n _ ⟨x,rfl⟩
    change send (e (n+1)) (e n) (T n) (e n x) = e n x
    rw [← compat n x,send_act,hf,compat]
  · rintro n _ ⟨y,hy,rfl⟩
    exact ⟨T n y,hb n y hy,(send_act _ _ _ y).symm⟩

include compat rise grow often in
theorem realize :
    ∃ g : LocalGeometry L, (∀ n, g.K n = LinearMap.range (e n).toLinearMap) ∧
      ∀ n (i : Idx L), g.A n i.val = (colour (p n).p i).map (e n).toLinearMap := by
  choose c hK hM using retract p j e compat grow
  refine ⟨{
    K := fun n => LinearMap.range (e n).toLinearMap
    A := A p e
    inside := inside p e
    grow := increase p j e compat grow
    bot := bottom p e
    size := size p e rise
    cut := c
    same := hK
    lower := ?_
    direct := ?_
    pairs := columns p j e compat grow often
  },fun _ => rfl,image p e⟩
  · intro n a
    rw [hM]
    exact lower p e n a
  · intro n i a hi x hx
    rw [hM]
    exact direct p e n i a hi x hx

#print axioms retract
#print axioms realize
#check @realize
end JoinSpatial
