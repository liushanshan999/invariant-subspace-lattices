import OrbitReaderScale
import OrbitHeadOutput

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitClosed OrbitClosed.Energy Finset
open scoped ENNReal
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (p : Scale)

def pairedAux (n : ℕ) (u v : X n → ℂ) :=
  link (a.i n) (a.i (n+1)) v + link (d.j n) (a.i (n+1)) ((d.t n : ℂ) • u)

def Packed : Prop :=
  ∀ n u v, w.G (n+1) (d.pack n u v) = d.pairedAux n (w.G n u) (w.G n v)

theorem paired_apart (n : ℕ) (u v : X n → ℂ) (k : X (n+1)) :
    link (a.i n) (a.i (n+1)) v k = 0 ∨ link (d.j n) (a.i (n+1)) u k = 0 := by
  by_cases h : a.i (n+1) k ∈ Set.range (a.i n)
  · right
    apply coord_put_off supScale (d.j n) u (n := a.i (n+1) k)
    rintro ⟨l,e⟩
    exact d.fresh n l (e.symm ▸ h)
  exact Or.inl (coord_put_off supScale (a.i n) v h)

theorem paired_pow (hp : p.val ≠ ∞) (n : ℕ) (u v : X n → ℂ) :
    size p (d.pairedAux n u v) ^ p.val.toReal =
      d.t n ^ p.val.toReal * size p u ^ p.val.toReal + size p v ^ p.val.toReal := by
  let z := (d.t n : ℂ) • u
  let U := link (d.j n) (a.i (n+1)) z
  let V := link (a.i n) (a.i (n+1)) v
  have h : size p (V + U) ^ p.val.toReal = size p V ^ p.val.toReal + size p U ^ p.val.toReal := by
    rw [size_pow p hp,size_pow p hp,size_pow p hp,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    have ht := (zero_lt_one.trans_le (real_one_le p hp)).ne'
    have dis : V k = 0 ∨ U k = 0 := d.paired_apart n z v k
    rcases dis with e|e <;> simp [e,Real.zero_rpow ht]
  rw [show d.pairedAux n u v = V + U from rfl,h,add_comm]
  unfold U V z
  rw [link_size p _ _ (d.inside n),link_size p _ _ (a.nested (Nat.le_succ n)),
    size_smul,Complex.norm_real,Real.norm_of_nonneg (d.pos n).le,
    Real.mul_rpow (d.pos n).le (size_nonneg _ _)]

theorem paired_max (n : ℕ) (u v : X n → ℂ) :
    size supScale (d.pairedAux n u v) ≤ max (d.t n * size supScale u) (size supScale v) := by
  let z := (d.t n : ℂ) • u
  let U := link (d.j n) (a.i (n+1)) z
  let V := link (a.i n) (a.i (n+1)) v
  have h : ‖V + U‖ ≤ max ‖U‖ ‖V‖ := by
    apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr
    intro k
    have dis : V k = 0 ∨ U k = 0 := d.paired_apart n z v k
    rw [Pi.add_apply]
    rcases dis with e|e
    · rw [e,zero_add]
      exact le_max_of_le_left (norm_le_pi_norm _ _)
    rw [e,add_zero]
    exact le_max_of_le_right (norm_le_pi_norm _ _)
  rw [show d.pairedAux n u v = V + U from rfl,size_sup]
  apply h.trans
  rw [← size_sup U,← size_sup V]
  unfold U V z
  rw [link_size supScale _ _ (d.inside n),link_size supScale _ _ (a.nested (Nat.le_succ n)),
    size_smul,Complex.norm_real,Real.norm_of_nonneg (d.pos n).le]

#print axioms paired_apart
#print axioms paired_pow
#print axioms paired_max
#check @paired_pow
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
