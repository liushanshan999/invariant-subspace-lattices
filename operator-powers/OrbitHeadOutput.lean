import OrbitHeadMixed
import OrbitEnergySupRounds

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows
open OrbitClosed OrbitClosed.Energy
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    (a : Windows X) (p : Scale)

/-- Evaluate the field on the finite window and pad the result by zero. -/
def extendField (F : ∀ n, (X n → ℂ) → (X n → ℂ)) (n : ℕ) (x : Space p) :=
  put p (a.i n) (F n (read p (a.i n) x))

theorem field_put (F : ∀ n, (X n → ℂ) → (X n → ℂ)) (n : ℕ) (v : X n → ℂ) :
    a.extendField p F n (put p (a.i n) v) = put p (a.i n) (F n v) := by
  rw [extendField,read_put]

theorem field_zero (F : ∀ n, (X n → ℂ) → (X n → ℂ)) {n : ℕ} (h : ∀ v, F n v = 0)
    (x : Space p) : a.extendField p F n x = 0 := by
  rw [extendField,h,map_zero]

namespace Palette.Corrections.Frames.Doubles
variable {J : ℕ → Type} [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles)

/-- The difference component uses the old-window read, so the insertion
is defined on the entire ambient sequence space. -/
def insertAt (n : ℕ) : Space p →ₗ[ℂ] Space p :=
  (put p (d.j n)).toLinearMap.comp
    (((d.t n : ℂ) • (w.G n).toLinearMap).comp (read p (a.i n)).toLinearMap)

theorem insert (n : ℕ) (x : Space p) :
    ‖d.insertAt p n x‖ ≤ d.t n * ‖(w.readout p).G n x‖ := by
  change ‖put p (d.j n) ((d.t n : ℂ) • w.G n (read p (a.i n) x))‖ ≤ _
  rw [put_norm,size_smul,Complex.norm_real,Real.norm_of_nonneg (d.pos n).le]
  exact mul_le_mul_of_nonneg_left (change_size p (a.i n) (w.G n) x) (d.pos n).le

/-- Output written in next-window coordinates; `u` is the left endpoint. -/
def pack (n : ℕ) (u v : X n → ℂ) :=
  link (a.i n) (a.i (n+1)) v +
    link (d.j n) (a.i (n+1)) ((d.t n : ℂ) • w.G n (u-v))

theorem pack_put (n : ℕ) (u v : X n → ℂ) :
    put p (a.i (n+1)) (d.pack n u v) =
      output (d.insertAt p n) (put p (a.i n) u) (put p (a.i n) v) := by
  rw [pack,map_add,put_link _ _ _ (a.nested (Nat.le_succ n)),
    put_link _ _ _ (d.inside n),output,← map_sub]
  change _ = _ + put p (d.j n) ((d.t n : ℂ) •
    w.G n (read p (a.i n) (put p (a.i n) (u-v))))
  rw [read_put]

theorem slot_range (n : ℕ) (x : Space p) :
    (r.cuts p).p n (d.slot p n x) = d.slot p n x := by
  change put p (a.i n) (read p (a.i n) (put p (a.i n)
    (d.U n (read p (a.i (n+1)) x)))) = _
  rw [read_put]
  rfl

theorem slot_cut (n : ℕ) (x : Space p) :
    d.slot p n ((r.cuts p).p (n+1) x) = d.slot p n x := by
  change put p (a.i n) (d.U n (read p (a.i (n+1)) (put p (a.i (n+1))
    (read p (a.i (n+1)) x)))) = _
  rw [read_put]
  rfl

include d in
theorem cross_bound (n : ℕ) (I : Idl P) (x : Space p) :
    ‖(w.readout p).G n ((r.cuts p).r n I x)‖ ≤
      ((r.cuts p).b n - (r.cuts p).b (n+1)) / 2 * ‖x‖ := by
  have hb : 0 ≤ (r.β n - r.β (n+1))/2 :=
    div_nonneg (sub_nonneg.mpr (r.dec (Nat.le_succ n))) (by norm_num)
  change ‖changeAt p (a.i n) (w.G n)
    (put p (a.i n) (r.delta n I (read p (a.i (n+1)) x)))‖ ≤ _
  rw [change_put,put_norm]
  exact (schur p _ hb (d.cross n I) _).trans
    (mul_le_mul_of_nonneg_left (read_le p _ x) hb)

#print axioms field_put
#print axioms field_zero
#print axioms insert
#print axioms pack_put
#print axioms slot_range
#print axioms slot_cut
#print axioms cross_bound
end Palette.Corrections.Frames.Doubles
end OrbitSeq.Windows
