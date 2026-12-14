import OrbitHeadMixed
import OrbitHeadJoin
import OrbitSeqWrite

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open OrbitRows OrbitClosed Filter Topology
open scoped ENNReal
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (p : Scale)

def factor (m : ℕ) := if hp : p.val = ∞ then (1 : ℝ) else (d.slots p hp).C m

def Separated (i : P) (x : Space p) : Prop :=
  ∀ᶠ m in atTop, ∀ K : Idl P, K.val i ≠ true → ∀ v ∈ f.part m K,
    4 * d.factor p m ≤ size p (w.G m (read p (a.i m) x - v))

theorem finite_separation (I : Idl P) (x : Space p) (hx : x ∉ (r.cuts p).heads.space I) :
    ∃ i : P, I.val i ≠ true ∧ ∃ z : ℂ, d.Separated p i (z • x) := by
  by_cases hp : p.val = ∞
  · obtain ⟨i,hi,z,h⟩ := (w.readout p).max_separate I x hx
    refine ⟨i,hi,z,?_⟩
    unfold Separated
    filter_upwards [h] with m hm
    intro K hk
    rw [factor,dif_pos hp,mul_one]
    exact (w.gap_finite p _ _ _ _).mp (hm K hk)
  obtain ⟨i,hi,z,h⟩ := (d.slots p hp).separate I x hx
  refine ⟨i,hi,z,?_⟩
  unfold Separated
  filter_upwards [h] with m hm
  intro K hk
  rw [factor,dif_neg hp]
  exact (w.gap_finite p _ _ _ _).mp (hm K hk)

variable {Z : ℕ → Type} [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)] (g : a.Copies Z)

/-- A finite interpolation requirement after separation. Outer error
and tail budgets are indexed by the batch; the coefficient bound is per layer. -/
def Targets : Prop :=
  ∀ i x, d.Separated p i x → ∀ y ∈ f.color p i, ∃ (E B D : ℕ → ℝ),
    Tendsto E atTop (𝓝 0) ∧ Tendsto D atTop (𝓝 0) ∧
    ∀ᶠ q in atTop, ∀ᶠ m in atTop, ∃ (U V : Op (X m)) (s : Finset ℕ) (c : ℕ → ℂ),
      g.Fit m (E m) (B q) U V s c ∧
      size p (U (read p (a.i m) x) - read p (a.i m) y) ≤ D q

/-- `Windows.realize` now takes this value with `(r.cuts p).heads`.
No limiting operator, abstract chart, retraction or polynomial lift is an input. -/
def direct_writes (join : f.Joins p) (targets : d.Targets p g) :
    Heads.Writes (r.cuts p).heads.toHeads (a.tower p).sections where
  color := f.color p
  zero := f.zero p
  join := f.join p join
  cover := f.cover p
  preserves := f.preserves p
  write I x hx := by
    obtain ⟨i,hi,z,hs⟩ := d.finite_separation p I x hx
    refine ⟨i,hi,?_⟩
    intro y hy
    obtain ⟨E,B,D,he,hd,hw⟩ := targets i _ hs y hy
    exact ⟨z,E,B,D,he,hd,g.write_eventually p _ _ E B D (f.color_cut p i y hy) hw⟩

#print axioms finite_separation
#check @direct_writes
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
