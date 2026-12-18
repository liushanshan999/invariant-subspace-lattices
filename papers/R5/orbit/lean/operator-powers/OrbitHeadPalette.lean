import OrbitHeadTrace

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows
open OrbitRows OrbitClosed Module Finset Filter Topology
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    (a : Windows X)

/-- Each layer can use its own finite set of colour names and coordinates. -/
structure Palette (J : ℕ → Type) [∀ n, Fintype (J n)]
    (P : Type) [SemilatticeSup P] [OrderBot P] where
  label : ∀ n, J n ↪ P
  nonzero : ∀ n j, label n j ≠ ⊥
  grow : Monotone (fun n => univ.map (label n))
  full : ∀ i : P, i ≠ ⊥ → ∃ n, i ∈ univ.map (label n)
  basis : ∀ n, Basis (J n × Fin (a.d n)) ℂ (X n → ℂ)
  acts : ∀ n, Build.Extends (basis n) (a.T n)
  inc : ∀ n I, (sectionOf (label n) (basis n) I).map (link (a.i n) (a.i (n+1))) ≤
    sectionOf (label (n+1)) (basis (n+1)) I

namespace Palette
variable {a} (f : a.Palette J P) (p : Scale)

def traces (n : ℕ) := univ.map (f.label n)

def part (n : ℕ) (I : Idl P) := sectionOf (f.label n) (f.basis n) I

def head (n : ℕ) (I : Idl P) : Submodule ℂ (Space p) :=
  (f.part n I).map (put p (a.i n)).toLinearMap

theorem head_mem (n : ℕ) (I : Idl P) (x : Space p) :
    x ∈ f.head p n I ↔ ∃ v ∈ f.part n I, put p (a.i n) v = x := Iff.rfl

theorem trace (n : ℕ) (I K : Idl P) (h : ∀ i ∈ f.traces n, I.val i = K.val i) :
    f.head p n I = f.head p n K := by
  unfold head part sectionOf
  rw [marks_eq _ _ _ h]

theorem closed (n : ℕ) (I : Idl P) : IsClosed (f.head p n I : Set (Space p)) := by
  unfold head
  exact Submodule.closed_of_finiteDimensional _

theorem mono (n : ℕ) (I K : Idl P) (h : Below I K) : f.head p n I ≤ f.head p n K :=
  Submodule.map_mono (section_mono _ _ _ _ h)

theorem step (I : Idl P) (n : ℕ) : f.head p n I ≤ f.head p (n+1) I := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := (f.head_mem _ _ _ _).mp hx
  exact ⟨_,f.inc n I ⟨v,hv,rfl⟩,put_link p _ _ (a.nested (Nat.le_succ n)) v⟩

theorem increasing (I : Idl P) : Monotone (fun n => f.head p n I) :=
  monotone_nat_of_le_succ (f.step p I)

theorem support (n : ℕ) (I : Idl P) (x : Space p) (hx : x ∈ f.head p n I) :
    cut p (a.i n) x = x := by
  obtain ⟨v,_,rfl⟩ := (f.head_mem _ _ _ _).mp hx
  rw [cut,ContinuousLinearMap.comp_apply,read_put]

theorem preserves (n : ℕ) (I : Idl P) :
    ∀ᶠ m in atTop, ∀ x ∈ f.head p n I, (a.tower p).sections.S m x ∈ f.head p m I := by
  filter_upwards [eventually_ge_atTop n] with m hm
  intro x hx
  obtain ⟨v,hv,rfl⟩ := (f.head_mem _ _ _ _).mp (f.increasing p I hm hx)
  refine ⟨_,section_stable _ _ I _ (f.acts m) ⟨v,hv,rfl⟩,?_⟩
  exact (lift_put p _ _ _).symm

#print axioms head_mem
#print axioms trace
#print axioms closed
#print axioms mono
#print axioms step
#print axioms increasing
#print axioms support
#print axioms preserves
end Palette
end OrbitSeq.Windows
