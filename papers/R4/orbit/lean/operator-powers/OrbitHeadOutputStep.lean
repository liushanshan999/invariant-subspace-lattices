import OrbitHeadOutputNorm

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy
open scoped ENNReal
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (p : Scale) (hp : p.val ≠ ∞) {N : ℕ}
    {W : Type} [PseudoMetricSpace W] (R : Reader (d.slots p hp) N W)

theorem gain_cut (n : ℕ) (x y : Space p) :
    gain R n (put p (a.i (n+1)) (read p (a.i (n+1)) x),
      put p (a.i (n+1)) (read p (a.i (n+1)) y)) = gain R n (x,y) := by
  have eq (z : Space p) : (d.slots p hp).u n (put p (a.i (n+1))
      (read p (a.i (n+1)) z)) = (d.slots p hp).u n z := d.slot_cut p n z
  simp only [gain,value,actual,eq]

def finiteTest (L : ℕ) (B : ℝ) (e : ℕ → ℝ) (F : ∀ n, (X n → ℂ) → (X n → ℂ)) : Prop :=
  ∀ n, N ≤ n → ∀ u v : X (n+1) → ℂ,
    w.fieldDiff p F (n+1) u v / (d.slots p hp).C (n+1) ≤
      mix p.val.toReal (d.t n ^ p.val.toReal)
        (w.fieldDiff p F n (d.U n u) (d.U n v) / (d.slots p hp).C n)
        (w.fieldDiff p F n (link (a.i (n+1)) (a.i n) u)
          (link (a.i (n+1)) (a.i n) v) / (d.slots p hp).C n) +
      (if n < N+L then (B / L) * gain R n (put p (a.i (n+1)) u,put p (a.i (n+1)) v)
        else 0) +
      (e n - e (n+1)) * (size p (w.G (n+1) (u-v)) / (d.slots p hp).C (n+1))

theorem finite_step {L : ℕ} {B : ℝ} {e : ℕ → ℝ} {F : ∀ n, (X n → ℂ) → (X n → ℂ)}
    (dec : Antitone e) (h : d.finiteTest p hp R L B e F) (n : ℕ) (hn : N ≤ n)
    (z : Space p × Space p) :
    variation (d.slots p hp) (a.extendField p F) (n+1) z ≤
      mix p.val.toReal (d.t n ^ p.val.toReal)
        (variation (d.slots p hp) (a.extendField p F) n (leftPair (d.slots p hp) n z))
        (variation (d.slots p hp) (a.extendField p F) n (rightPair (r.cuts p) n z)) +
      (if n < N+L then (B / L) * gain R n z else 0) +
      (e n - e (n+1)) * Energy.gauge (d.slots p hp) (n+1) z := by
  obtain ⟨x,y⟩ := z
  have hh := h n hn (read p (a.i (n+1)) x) (read p (a.i (n+1)) y)
  rw [d.gain_cut] at hh
  have hl (x : Space p) : read p (a.i n) ((d.slots p hp).u n x) =
      d.U n (read p (a.i (n+1)) x) := d.left_read p n x
  simp only [variation,Energy.gauge,leftPair,rightPair,w.norm_field,hl,right_read]
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (w.diff_read p (n+1) x y) ((d.slots p hp).Cpos (n+1)).le)
      (sub_nonneg.mpr (dec (Nat.le_succ n)))))

#print axioms gain_cut
#print axioms finite_step
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
