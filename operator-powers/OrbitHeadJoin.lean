import OrbitHeadFamily
import OrbitBatch

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette
open OrbitRows OrbitRows.Splice OrbitRows.Splice.Geo OrbitClosed Filter Topology
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} (f : a.Palette J P) (p : Scale)

/-- The source basis vector is measured after padding to the actual
window in which the approximating combination is produced. -/
def Joins : Prop :=
  ∀ n (j : J n) (k : Fin (a.d n)) (u v : P), f.label n j ≤ u ⊔ v →
    ∀ ε : ℝ, 0 < ε → ∃ m, n ≤ m ∧ ∃ S : Finset (J m),
      (∀ z ∈ S, f.label m z = u ∨ f.label m z = v) ∧
      ∃ w ∈ colours (f.basis m) S 0,
        size p (link (a.i n) (a.i m) (f.basis n (j,k)) - w) < ε

theorem join (h : f.Joins p) (i u v : P) (hi : i ≤ u ⊔ v) :
    f.color p i ⊆ closure (Submodule.span ℂ (f.color p u ∪ f.color p v) : Set (Space p)) := by
  rintro _ ⟨n,j,k,rfl,rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨m,hm,S,hs,w,hw,distw⟩ := h n j k u v hi ε he
  have hp : ∀ z ∈ S, f.color p (f.label m z) ⊆ f.color p u ∪ f.color p v := by
    intro z hz y hy
    rcases hs z hz with h₁|h₂
    · exact Or.inl (h₁ ▸ hy)
    exact Or.inr (h₂ ▸ hy)
  refine ⟨put p (a.i m) w,f.span_color p m S _ hp ⟨w,hw,rfl⟩,?_⟩
  rw [dist_eq_norm,← put_link p _ _ (a.nested hm),← map_sub,put_norm]
  exact distw

/-- All the order and invariance fields of `Writes` come from the
labelled finite matrices. The only remaining input is the batch itself. -/
def writes (r : f.Corrections) (h : f.Joins p) (g : Charts (r.cuts p))
    (make : ∀ i x, (∀ᶠ m in atTop, ∀ K : Idl P, K.val i ≠ true →
      4 * g.C m ≤ gap (r.cuts p) g.G x m K) → ∀ y ∈ f.color p i,
      Batches (a.tower p).sections x y) :
    Heads.Writes (r.cuts p).heads.toHeads (a.tower p).sections :=
  g.writes _ (f.color p) (f.zero p) (f.join p h) (f.cover p) (f.preserves p) make

#print axioms join
#check @writes
end OrbitSeq.Windows.Palette
