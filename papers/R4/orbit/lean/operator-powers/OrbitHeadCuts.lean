import OrbitHeadTest

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette
open OrbitRows OrbitClosed Filter Topology
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} (f : a.Palette J P)

/-- The reverse `link` is the plain coordinate restriction. The full
retraction `R` need not be small; only its difference from this link is. -/
structure Corrections where
  β : ℕ → ℝ
  dec : Antitone β
  cap : β 0 ≤ 1
  vanish : Tendsto β atTop (𝓝 0)
  R : ∀ n, Idl P → (X (n+1) → ℂ) →ₗ[ℂ] (X n → ℂ)
  localTrace : ∀ n (I K : Idl P), (∀ i ∈ f.traces (n+1), I.val i = K.val i) → R n I = R n K
  skip : ∀ n I v, (R n I - link (a.i (n+1)) (a.i n)) (link (a.i n) (a.i (n+1)) v) = 0
  small : ∀ n I, Bound (coeff (R n I - link (a.i (n+1)) (a.i n))) ((β n - β (n+1))/2)
  retreat : ∀ n I, (f.part (n+1) I).map (R n I) ≤ f.part n I

namespace Corrections
variable {f} (r : f.Corrections) (p : Scale)

def delta (n : ℕ) (I : Idl P) := r.R n I - link (a.i (n+1)) (a.i n)
def correction (n : ℕ) (I : Idl P) := liftRect p (a.i (n+1)) (a.i n) (r.delta n I)

theorem correct (n : ℕ) (I : Idl P) (x : Space p) :
    r.correction p n I x = put p (a.i n) (r.delta n I (read p (a.i (n+1)) x)) := rfl

theorem read_next (n : ℕ) (I : Idl P) (x : Space p) :
    r.correction p n I (cut p (a.i (n+1)) x) = r.correction p n I x := by
  rw [correct,cut,ContinuousLinearMap.comp_apply,read_put,correct]

theorem old_range (n : ℕ) (I : Idl P) (x : Space p) :
    cut p (a.i n) (r.correction p n I x) = r.correction p n I x := by
  rw [correct,cut,ContinuousLinearMap.comp_apply,read_put]

theorem skip_old (n : ℕ) (I : Idl P) (x : Space p) :
    r.correction p n I (cut p (a.i n) x) = 0 := by
  rw [correct,cut,ContinuousLinearMap.comp_apply,read_link,delta,r.skip,map_zero]

theorem retreat_at (n : ℕ) (I : Idl P) (v : X (n+1) → ℂ) :
    cut p (a.i n) (put p (a.i (n+1)) v) + r.correction p n I (put p (a.i (n+1)) v) =
      put p (a.i n) (r.R n I v) := by
  rw [correct,read_put,cut,ContinuousLinearMap.comp_apply,read_link,delta,
    LinearMap.sub_apply,← map_add,add_comm,sub_add_cancel]

theorem small_step (n : ℕ) (I : Idl P) :
    ‖r.correction p n I‖ ≤ (r.β n - r.β (n+1)) / 2 :=
  liftRect_norm _ _ _ _ (div_nonneg (sub_nonneg.mpr (r.dec (Nat.le_succ n))) (by norm_num))
    (r.small n I)

def cuts : Cuts P (Space p) where
  L := f.head p
  traces := f.traces
  grow := f.grow
  trace := f.trace p
  closed := f.closed p
  mono := f.mono p
  inc := f.step p
  p n := cut p (a.i n)
  contract n := cut_norm p (a.i n)
  nested n x := (cut_nested p _ _ (a.nested (Nat.le_succ n)) x).1
  idem n := cut_idem p (a.i n)
  trunc := exhaust p a.i a.full
  support := f.support p
  b := r.β
  dec := r.dec
  cap := r.cap
  vanish := r.vanish
  r := r.correction p
  read := r.read_next p
  range := r.old_range p
  skip := r.skip_old p
  small := r.small_step p
  localTrace n I K h := by rw [correction,correction,delta,delta,r.localTrace n I K h]
  retreat n I x hx := by
    obtain ⟨v,hv,rfl⟩ := (f.head_mem _ _ _ _).mp hx
    rw [retreat_at]
    exact ⟨_,r.retreat n I ⟨v,hv,rfl⟩,rfl⟩
  test := f.test p
  miss := f.miss p
  hit := f.hit p

#print axioms correct
#print axioms read_next
#print axioms old_range
#print axioms skip_old
#print axioms retreat_at
#print axioms small_step
end Corrections
end OrbitSeq.Windows.Palette
