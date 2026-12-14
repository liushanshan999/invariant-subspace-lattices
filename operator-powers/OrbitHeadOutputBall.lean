import OrbitHeadOutput

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (p : Scale)

def ballTest (N : ℕ) (F : ∀ n, (X n → ℂ) → (X n → ℂ))
    (y : Space p) (e : ℕ → ℝ) (q : ℕ → Space p → ℂ) : Prop :=
  ∀ n, N ≤ n → ∀ v, size p v ≤ (n:ℝ)+2 →
    size p (F (n+1) v -
      d.pack n (F n (d.U n v)) (F n (link (a.i (n+1)) (a.i n) v)) -
      d.pack n 0 (q n (put p (a.i (n+1)) v) • read p (a.i n) y)) ≤ e n - e (n+1)

theorem slot_put (n : ℕ) (v : X (n+1) → ℂ) :
    d.slot p n (put p (a.i (n+1)) v) = put p (a.i n) (d.U n v) := by
  change put p (a.i n) (d.U n (read p (a.i (n+1)) (put p (a.i (n+1)) v))) = _
  rw [read_put]

theorem ball {N : ℕ} {F : ∀ n, (X n → ℂ) → (X n → ℂ)}
    {y : Space p} {e : ℕ → ℝ} {q : ℕ → Space p → ℂ}
    (hy : cut p (a.i N) y = y) (h : d.ballTest p N F y e q) :
    onBall (r.cuts p) N (d.insertAt p) (fun n => (d.slot p n).toLinearMap)
      (a.extendField p F) y e q := by
  intro n hn z hz hz'
  have hny : put p (a.i n) (read p (a.i n) y) = y := by
    simpa only [hy] using (cut_nested p (a.i N) (a.i n) (a.nested hn) y).2
  let v := read p (a.i (n+1)) z
  have hv : put p (a.i (n+1)) v = z := hz
  have hh := h n hn v ((read_le p _ z).trans hz')
  rw [← put_norm p (a.i (n+1)),map_sub,map_sub,d.pack_put,d.pack_put,map_zero,
    map_smul,hny] at hh
  rw [← hv]
  change ‖a.extendField p F (n+1) (put p (a.i (n+1)) v) -
    output _ (a.extendField p F n (d.slot p n (put p (a.i (n+1)) v)))
      (a.extendField p F n (cut p (a.i n) (put p (a.i (n+1)) v))) - _‖ ≤ _
  rw [a.field_put,d.slot_put,a.field_put,cut,ContinuousLinearMap.comp_apply,
    read_link,a.field_put]
  exact hh

#print axioms slot_put
#print axioms ball
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
