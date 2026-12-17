import OrbitReaderTest

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy Finset
open scoped ENNReal
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (p : Scale) {i : P} {N L : ℕ}
    (t : ∀ n, Traces (r.cuts p) i n) (F : ∀ n, (X n → ℂ) → X n → ℂ) (y : Space p)

theorem pack_target (h : d.Packed) (n : ℕ) (v : X n → ℂ) :
    size p (w.G (n+1) (d.pack n 0 v)) / d.factor p (n+1) ≤
      size p (w.G n v) / d.factor p n := by
  by_cases hp : p.val = ∞
  · have eq : p = supScale := Subtype.ext hp
    subst p
    rw [factor,factor,dif_pos hp,dif_pos hp,div_one,div_one]
    apply (d.packed_max h n 0 v).trans
    rw [map_zero,size_zero,mul_zero]
    exact max_le (size_nonneg _ _) le_rfl
  let s := d.slots p hp
  have hv := div_nonneg (size_nonneg p (w.G n v)) (s.Cpos n).le
  have ht := Real.rpow_nonneg (d.pos n).le p.val.toReal
  rw [factor,factor,dif_neg hp,dif_neg hp,d.packed_mix p h hp,map_zero,size_zero,zero_div]
  exact (mix_mono s.hp ht le_rfl hv hv le_rfl).trans_eq (mix_same s.hp ht hv)

theorem pack_price (h : d.Packed) {B : ℝ}
    (bound : ∀ n ∈ Ico N (N+L), ‖(w.readout p).G n y‖ ≤ B * d.factor p n)
    (n : ℕ) (hn : N ≤ n) (x z : X (n+1) → ℂ) :
    size p (w.G (n+1) (d.pack n 0
        ((d.priceAt p N L t n x - d.priceAt p N L t n z) • read p (a.i n) y))) /
      d.factor p (n+1) ≤
    if n < N+L then (B / L) *
      |fire (d.measured p N t n (put p (a.i (n+1)) x)) -
        fire (d.measured p N t n (put p (a.i (n+1)) z))| else 0 := by
  apply (d.pack_target p h n _).trans
  rw [map_smul,size_smul,mul_div_assoc]
  split
  · rename_i hl
    have hy : size p (w.G n (read p (a.i n) y)) / d.factor p n ≤ B :=
      (div_le_iff₀ (zero_lt_one.trans_le (d.factor_bounds p n).1)).mpr
        ((change_size p (a.i n) (w.G n) y).trans (bound n (mem_Ico.mpr ⟨hn,hl⟩)))
    apply (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans
    rw [d.price_diff p N L t n x z hl]
    exact le_of_eq (by ring)
  rename_i hl
  simp only [priceAt,if_neg hl,sub_self,norm_zero,zero_mul,le_refl]

theorem paid (h : d.Packed) {B : ℝ} {e : ℕ → ℝ}
    (bound : ∀ n ∈ Ico N (N+L), ‖(w.readout p).G n y‖ ≤ B * d.factor p n)
    (test : d.ProofAt p N L t F y e) (n : ℕ) (hn : N ≤ n) (x z : X (n+1) → ℂ) :
    size p (w.G (n+1) (F (n+1) x - F (n+1) z)) / d.factor p (n+1) ≤
    size p (w.G (n+1) (d.copiesAt F n x - d.copiesAt F n z)) / d.factor p (n+1) +
    (if n < N+L then (B / L) *
      |fire (d.measured p N t n (put p (a.i (n+1)) x)) -
        fire (d.measured p N t n (put p (a.i (n+1)) z))| else 0) +
    (e n - e (n+1)) * (size p (w.G (n+1) (x-z)) / d.factor p (n+1)) := by
  have le := ((test n hn).2 x z).trans
    (add_le_add (d.ideal_bound p N L t F y n x z) le_rfl)
  apply (div_le_div_of_nonneg_right le (zero_le_one.trans (d.factor_bounds p (n+1)).1)).trans
  rw [add_div,add_div,mul_div_assoc]
  exact add_le_add (add_le_add le_rfl (d.pack_price p t y h bound n hn x z)) le_rfl

#print axioms pack_target
#print axioms pack_price
#print axioms paid
#check @paid
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
