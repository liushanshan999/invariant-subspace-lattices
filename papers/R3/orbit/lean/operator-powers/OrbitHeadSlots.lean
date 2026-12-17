import OrbitHeadReadout
import OrbitHeadDisjoint

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames
open OrbitRows OrbitClosed Filter Topology
open scoped ENNReal
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} (w : r.Frames)

/-- These are finite identities on the difference and auxiliary frames.
The second copy carries `t G (U - old)` physically and `t G U` after
the change of frame. `D` is the correction for the left reading. -/
structure Doubles where
  t : ℕ → ℝ
  pos : ∀ n, 0 < t n
  cap : ∀ n, t n ≤ 1
  j : ∀ n, X n ↪ ℕ
  inside : ∀ n, Set.range (j n) ⊆ Set.range (a.i (n+1))
  fresh : ∀ n k, j n k ∉ Set.range (a.i n)
  U : ∀ n, (X (n+1) → ℂ) →ₗ[ℂ] (X n → ℂ)
  phys : ∀ n v, link (a.i (n+1)) (j n) v =
    (t n : ℂ) • w.G n (U n v - link (a.i (n+1)) (a.i n) v)
  aux : ∀ n v, link (a.i (n+1)) (j n) (w.G (n+1) v) = (t n : ℂ) • w.G n (U n v)
  D : ∀ n, Idl P → (X (n+1) → ℂ) →ₗ[ℂ] (X n → ℂ)
  retreat : ∀ n I, (f.part (n+1) I).map (U n + D n I) ≤ f.part n I
  cross : ∀ n I, Bound (coeff ((w.G n).toLinearMap.comp (r.delta n I)))
    ((r.β n - r.β (n+1))/2)
  left : ∀ n I, Bound (coeff ((w.G n).toLinearMap.comp (D n I))) ((r.β n - r.β (n+1))/2)
  small : ∀ n I, Bound (coeff ((w.G n).toLinearMap.comp
    ((D n I).comp (w.G (n+1)).symm.toLinearMap))) ((r.β n - r.β (n+1))/2)

namespace Doubles
variable {w} (d : w.Doubles) (p : Scale)

def slot (n : ℕ) := liftRect p (a.i (n+1)) (a.i n) (d.U n)
def leftFix (n : ℕ) (I : Idl P) := liftRect p (a.i (n+1)) (a.i n) (d.D n I)

theorem retreat_at (n : ℕ) (I : Idl P) (y : Space p) (hy : y ∈ f.head p (n+1) I) :
    d.slot p n y + d.leftFix p n I y ∈ f.head p n I := by
  obtain ⟨v,hv,rfl⟩ := (f.head_mem _ _ _ _).mp hy
  change put p (a.i n) (d.U n (read p (a.i (n+1)) (put p (a.i (n+1)) v))) +
    put p (a.i n) (d.D n I (read p (a.i (n+1)) (put p (a.i (n+1)) v))) ∈ _
  rw [read_put,← map_add]
  exact ⟨_,d.retreat n I ⟨v,hv,rfl⟩,rfl⟩

theorem fresh_read (n : ℕ) (x : Space p) :
    link (a.i (n+1)) (d.j n) (read p (a.i (n+1)) x) = read p (d.j n) x := by
  rw [← read_link p]
  funext k
  exact cut_on p _ x (d.inside n ⟨k,rfl⟩)

theorem aux_size (n : ℕ) (x : Space p) :
    size p (read p (d.j n) (changeAt p (a.i (n+1)) (w.G (n+1)) x)) =
      d.t n * ‖changeAt p (a.i n) (w.G n) (d.slot p n x)‖ := by
  rw [← d.fresh_read,change_read,d.aux,size_smul,Complex.norm_real,
    Real.norm_of_nonneg (d.pos n).le]
  change _ = d.t n * ‖changeAt p (a.i n) (w.G n)
    (put p (a.i n) (d.U n (read p (a.i (n+1)) x)))‖
  rw [change_put,put_norm]

theorem phys_size (n : ℕ) (x : Space p) :
    size p (read p (d.j n) x) = d.t n * ‖changeAt p (a.i n) (w.G n)
      (d.slot p n (cut p (a.i (n+1)) x) - cut p (a.i n) x)‖ := by
  rw [← d.fresh_read,d.phys,crop_read,size_smul,Complex.norm_real,
    Real.norm_of_nonneg (d.pos n).le]
  change _ = d.t n * ‖changeAt p (a.i n) (w.G n)
    (put p (a.i n) (d.U n (read p (a.i (n+1)) (put p (a.i (n+1)) (read p (a.i (n+1)) x)))) -
      put p (a.i n) (read p (a.i n) x))‖
  rw [read_put,← map_sub,change_put,put_norm]

theorem blocks (hp : p.val ≠ ∞) (n : ℕ) (x : Space p) :
    d.t n ^ p.val.toReal * ‖changeAt p (a.i n) (w.G n) (d.slot p n x)‖ ^ p.val.toReal +
      ‖changeAt p (a.i n) (w.G n) (cut p (a.i n) x)‖ ^ p.val.toReal ≤
      ‖changeAt p (a.i (n+1)) (w.G (n+1)) x‖ ^ p.val.toReal := by
  let y := changeAt p (a.i (n+1)) (w.G (n+1)) x
  have h := pair_read p (a.i n) (d.j n) hp _ (a.nested (Nat.le_succ n))
    (d.inside n) (d.fresh n) y
  have hh := h.trans (Real.rpow_le_rpow (size_nonneg _ _) (read_le p _ y) ENNReal.toReal_nonneg)
  unfold y at hh
  rw [d.aux_size,w.old_read,Real.mul_rpow (d.pos n).le (norm_nonneg _)] at hh
  rw [cut,ContinuousLinearMap.comp_apply,change_put,put_norm]
  exact hh

theorem disjoint (hp : p.val ≠ ∞) (x : Space p) :
    Summable fun n => (d.t n * ‖changeAt p (a.i n) (w.G n)
      (d.slot p n (cut p (a.i (n+1)) x) - cut p (a.i n) x)‖) ^ p.val.toReal := by
  simpa only [d.phys_size] using a.fresh_sum p hp d.j d.inside d.fresh x

#print axioms retreat_at
#print axioms fresh_read
#print axioms aux_size
#print axioms phys_size
#print axioms blocks
#print axioms disjoint
end Doubles
end OrbitSeq.Windows.Palette.Corrections.Frames
