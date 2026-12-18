import OrbitHeadOutput
import OrbitSeqTail

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Copies
open OrbitRows OrbitLimit Filter
variable {X Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)] {a : Windows X}
    (g : a.Copies Z) (p : Scale) (F : ∀ n, (X n → ℂ) → (X n → ℂ))
    (e : ℕ → ℝ) (A : ℝ)

/-- Fit is input-dependent. Only the auxiliary price A must be uniform
over the input and every sufficiently late window in a round. -/
def FieldFit : Prop :=
  ∀ x : Space p, ∀ᶠ m in atTop, ∃ (U V : Op (X m)) (s : Finset ℕ) (c : ℕ → ℂ),
    g.Fit m (e m) A U V s c ∧ U (read p (a.i m) x) = F m (read p (a.i m) x)

theorem field_lift (h : g.FieldFit p F e A) (x : Space p) :
    ∀ᶠ m in atTop, ∃ l : Lift (a.tower p).sections m (e m) A,
      l.U ((a.tower p).sections.P m x) = a.extendField p F m (cut p (a.i m) x) := by
  filter_upwards [h x] with m hm
  obtain ⟨U,V,s,c,hf,he⟩ := hm
  obtain ⟨l,hu,_⟩ := hf.lift_exists p
  refine ⟨l,?_⟩
  rw [hu]
  change lift p (a.i m) U (put p (a.i m) (read p (a.i m) x)) =
    a.extendField p F m (put p (a.i m) (read p (a.i m) x))
  rw [lift_put,a.field_put,he]

#print axioms field_lift
end OrbitSeq.Windows.Copies
