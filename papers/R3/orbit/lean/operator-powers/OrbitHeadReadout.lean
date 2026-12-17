import OrbitHeadChange
import OrbitHeadCuts
import OrbitGeometry

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections
open OrbitRows OrbitClosed Filter Topology
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} (r : f.Corrections)

/-- All operator estimates are on finite physical or auxiliary matrices.
The old block of the auxiliary matrix reads the old physical coordinates. -/
structure Frames where
  A : ℕ → ℝ
  pos : ∀ n, 0 ≤ A n
  budget : Tendsto (fun n => (f.traces n).card * A n * r.β n) atTop (𝓝 0)
  test : ∀ n i, i ∈ f.traces n → Good (pick (f.label n) (f.basis n) i) (A n)
  G : ∀ n, (X n → ℂ) ≃ₗ[ℂ] (X n → ℂ)
  old : ∀ n v, link (a.i (n+1)) (a.i n) (G (n+1) v) =
    G n (link (a.i (n+1)) (a.i n) v)
  small : ∀ n I, Bound (coeff ((G n).toLinearMap.comp
    ((r.delta n I).comp (G (n+1)).symm.toLinearMap))) ((r.β n - r.β (n+1))/2)

namespace Frames
variable {r} (w : r.Frames) (p : Scale)

theorem crop_read (n : ℕ) (x : Space p) :
    link (a.i (n+1)) (a.i n) (read p (a.i (n+1)) x) = read p (a.i n) x := by
  rw [← read_link p]
  funext j
  exact cut_on p (a.i (n+1)) x (a.nested (Nat.le_succ n) ⟨j,rfl⟩)

theorem old_read (n : ℕ) (x : Space p) :
    read p (a.i n) (changeAt p (a.i (n+1)) (w.G (n+1)) x) =
      w.G n (read p (a.i n) x) := by
  rw [← crop_read p n,change_read,w.old,crop_read]

theorem restrict (n : ℕ) (x : Space p) :
    ‖changeAt p (a.i n) (w.G n) (cut p (a.i n) x)‖ ≤
      ‖changeAt p (a.i (n+1)) (w.G (n+1)) x‖ := by
  rw [cut,ContinuousLinearMap.comp_apply,change_put,put_norm,← w.old_read]
  exact read_le _ _ _

def readout : Readout (r.cuts p) where
  A := w.A
  posA := w.pos
  budget := w.budget
  decomp := f.decomp p
  testBound n i hi := f.test_bound p n i (w.pos n) (w.test n i hi)
  G n := (changeAt p (a.i n) (w.G n)).toLinearMap
  inv n := change_lower p (a.i n) (w.G n)
  restrict := w.restrict p
  small n I := change_rect p (a.i n) (w.G n) (a.i (n+1)) (w.G (n+1)) (r.delta n I)
    (div_nonneg (sub_nonneg.mpr (r.dec (Nat.le_succ n))) (by norm_num)) (w.small n I)

theorem gap_finite (x : Space p) (n : ℕ) (I : Idl P) (t : ℝ) :
    t ≤ gap (r.cuts p) (w.readout p).G x n I ↔
      ∀ v ∈ f.part n I, t ≤ size p (w.G n (read p (a.i n) x - v)) := by
  rw [gap_iff]
  have e (v : X n → ℂ) :
      ‖(w.readout p).G n ((r.cuts p).p n x - put p (a.i n) v)‖ =
        size p (w.G n (read p (a.i n) x - v)) := by
    change ‖changeAt p (a.i n) (w.G n)
      (put p (a.i n) (read p (a.i n) x) - put p (a.i n) v)‖ = _
    rw [← map_sub,change_put,put_norm]
  constructor
  · intro h v hv
    rw [← e]
    exact h _ ⟨v,hv,rfl⟩
  intro h y hy
  obtain ⟨v,hv,rfl⟩ := (f.head_mem _ _ _ _).mp hy
  rw [e]
  exact h v hv

#print axioms crop_read
#print axioms old_read
#print axioms restrict
#print axioms gap_finite
end Frames
end OrbitSeq.Windows.Palette.Corrections
