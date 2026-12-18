import OrbitHeadOutputNorm

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (p : Scale) {N L : ℕ}
    (b : SupBatch (w.readout p) N L) (hu : ∀ n, b.u n = (d.slot p n).toLinearMap)

include hu in
theorem sup_gain_cut (n : ℕ) (x y : Space p) :
    b.gain n (put p (a.i (n+1)) (read p (a.i (n+1)) x),
      put p (a.i (n+1)) (read p (a.i (n+1)) y)) = b.gain n (x,y) := by
  have eq (z : Space p) : b.u n (put p (a.i (n+1))
      (read p (a.i (n+1)) z)) = b.u n z := by
    rw [hu]
    exact d.slot_cut p n z
  simp only [SupBatch.gain,SupBatch.value,eq]

def supTest (B : ℝ) (e : ℕ → ℝ) (F : ∀ n, (X n → ℂ) → (X n → ℂ)) : Prop :=
  ∀ n, N ≤ n → ∀ u v : X (n+1) → ℂ,
    w.fieldDiff p F (n+1) u v ≤
      max (d.t n * w.fieldDiff p F n (d.U n u) (d.U n v))
        (w.fieldDiff p F n (link (a.i (n+1)) (a.i n) u)
          (link (a.i (n+1)) (a.i n) v)) +
      (if n < N+L then (B / L) * b.gain n (put p (a.i (n+1)) u,put p (a.i (n+1)) v)
        else 0) + (e n - e (n+1)) * size p (w.G (n+1) (u-v))

include hu in
theorem sup_step {B : ℝ} {e : ℕ → ℝ} {F : ∀ n, (X n → ℂ) → (X n → ℂ)}
    (dec : Antitone e) (h : d.supTest p b B e F) (n : ℕ) (hn : N ≤ n)
    (z : Space p × Space p) :
    SupBatch.variation (w.readout p) (a.extendField p F) (n+1) z ≤
      max (d.t n * SupBatch.variation (w.readout p) (a.extendField p F) n (b.pair n z))
        (SupBatch.variation (w.readout p) (a.extendField p F) n (rightPair (r.cuts p) n z)) +
      (if n < N+L then (B / L) * b.gain n z else 0) +
      (e n - e (n+1)) * SupBatch.g (w.readout p) (n+1) z := by
  obtain ⟨x,y⟩ := z
  have hh := h n hn (read p (a.i (n+1)) x) (read p (a.i (n+1)) y)
  rw [d.sup_gain_cut p b hu] at hh
  have hl (x : Space p) : read p (a.i n) (b.u n x) =
      d.U n (read p (a.i (n+1)) x) := by
    rw [hu]
    exact d.left_read p n x
  simp only [SupBatch.variation,SupBatch.g,SupBatch.pair,rightPair,w.norm_field,hl,right_read]
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (w.diff_read p (n+1) x y) (sub_nonneg.mpr (dec (Nat.le_succ n)))))

#print axioms sup_gain_cut
#print axioms sup_step
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
