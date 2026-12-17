import OrbitHeadCuts

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette
open OrbitRows OrbitRows.Splice OrbitRows.Splice.Geo OrbitClosed Filter Topology
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} (f : a.Palette J P) (p : Scale)

def color (i : P) : Set (Space p) :=
  {x | ∃ (n : ℕ) (j : J n) (k : Fin (a.d n)), f.label n j = i ∧
    put p (a.i n) (f.basis n (j,k)) = x}

theorem zero (y : Space p) (hy : y ∈ f.color p ⊥) : y = 0 := by
  obtain ⟨n,j,_,hj,_⟩ := hy
  exact (f.nonzero n j hj).elim

theorem color_cut (i : P) (y : Space p) (hy : y ∈ f.color p i) :
    ∃ n, cut p (a.i n) y = y := by
  obtain ⟨n,j,k,_,rfl⟩ := hy
  refine ⟨n,?_⟩
  rw [cut,ContinuousLinearMap.comp_apply,read_put]

theorem span_color (n : ℕ) (S : Finset (J n)) (C : Set (Space p))
    (h : ∀ j ∈ S, f.color p (f.label n j) ⊆ C) :
    (colours (f.basis n) S 0).map (put p (a.i n)).toLinearMap ≤ Submodule.span ℂ C := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply colours_le
  intro j hj
  apply Submodule.span_le.mpr
  rintro _ ⟨k,_,rfl⟩
  exact Submodule.subset_span (h j hj ⟨n,j,k,rfl,rfl⟩)

theorem cover (n : ℕ) (I : Idl P) :
    f.head p n I ≤ Submodule.span ℂ {y | ∃ i, I.val i = true ∧ y ∈ f.color p i} := by
  apply f.span_color
  intro j hj y hy
  exact ⟨_,(mark_iff _ _ _).mp hj,hy⟩

theorem union_span (I : Idl P) :
    (⨆ n, f.head p n I) = Submodule.span ℂ {y | ∃ i, I.val i = true ∧ y ∈ f.color p i} := by
  apply le_antisymm (iSup_le fun n => f.cover p n I)
  apply Submodule.span_le.mpr
  rintro _ ⟨_,hi,n,j,k,rfl,rfl⟩
  apply le_iSup (fun m => f.head p m I) n
  exact ⟨_,section_basis _ _ _ j hi k,rfl⟩

/-- The algebraic family is a single set of scalar sequences, with no
choice of ambient norm in its definition. -/
def family (I : Idl P) : Set (ℕ → ℂ) :=
  {w | ∃ (n : ℕ) (v : X n → ℂ), v ∈ f.part n I ∧
    ∀ k, w k = ∑ j, if k = a.i n j then v j else 0}

theorem supported (I : Idl P) (w : ℕ → ℂ) (hw : w ∈ f.family I) :
    (Function.support w).Finite := by
  obtain ⟨n,v,_,h⟩ := hw
  apply (Set.finite_range (a.i n)).subset
  intro k hk
  by_contra hn
  apply hk
  rw [h]
  exact Finset.sum_eq_zero fun j _ => if_neg fun eq => hn ⟨j,eq.symm⟩

theorem family_iff (I : Idl P) (x : Space p) :
    (fun k => coord p k x) ∈ f.family I ↔ x ∈ ⨆ n, f.head p n I := by
  rw [Submodule.mem_iSup_of_directed _ (f.increasing p I).directed_le]
  constructor
  · rintro ⟨n,v,hv,h⟩
    refine ⟨n,(f.head_mem _ _ _ _).mpr ⟨v,hv,?_⟩⟩
    exact OrbitSeq.ext p fun k => (coord_put _ _ _ _).trans (h k).symm
  rintro ⟨n,hx⟩
  obtain ⟨v,hv,rfl⟩ := (f.head_mem _ _ _ _).mp hx
  exact ⟨n,v,hv,coord_put _ _ _⟩

theorem closure_family (r : f.Corrections) (I : Idl P) :
    ((r.cuts p).heads.toHeads.M I : Set (Space p)) =
      closure {x : Space p | (fun k => coord p k x) ∈ f.family I} := by
  have h : {x : Space p | (fun k => coord p k x) ∈ f.family I} =
      (↑(⨆ n, f.head p n I) : Set (Space p)) := Set.ext (f.family_iff p I)
  rw [h]
  rfl

#print axioms zero
#print axioms color_cut
#print axioms span_color
#print axioms cover
#print axioms union_span
#print axioms supported
#print axioms family_iff
#print axioms closure_family
end OrbitSeq.Windows.Palette
