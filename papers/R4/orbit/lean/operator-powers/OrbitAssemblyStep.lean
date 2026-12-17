import OrbitAssemblyMaps

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Assembly
open Build OrbitInsert Module Finset
attribute [local instance] Growth.dockEq Growth.stepEq Growth.spaceEq tailEq newEq

variable {J K X : Type} {d m : ℕ} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X]
    (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X) (ht : Extends b T)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)
    (B : ℕ) (q : Fin m → Rule (J ⊕ K)) (α ω : ℂ) (M : ℕ)
    (r η ζ δ β ε : ℝ)

/-- Data of one ordinary enlargement. `returns` retains the original
retraction and join witnesses in the coordinate system where they were built. -/
structure Step where
  p : Params
  size : Size d B m M p η
  S : Finset ℕ
  P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)
  support : S ⊆ Ico B p.next
  C : Op (New J K X d B m p)
  C' : Op (New J K X d B m p)
  w : Basis ((J ⊕ K) × Fin p.next) ℂ (New J K X d B m p → ℂ)
  w' : Basis ((J ⊕ K) × Fin p.next) ℂ (New J K X d B m p → ℂ)
  ext : Extends w C
  ext' : Extends w' C'
  basis : ∀ i, H J K X d B m p G ha (w i) = w' i
  comm : ∀ x, H J K X d B m p G ha (C x) = C' (H J K X d B m p G ha x)
  phys : Chart (e J K X d B m p) T (G.conj T) (L J K d B m p) C d p.next p.k α ω r ζ
  aux : Chart (e J K X d B m p) (G.conj T) (G.conj T) (L J K d B m p) C' d p.next p.k α ω r ζ
  lift : Carry.Lift b T (lower J) S P C C' (D b ht G ha K B m p) (D' b ht G ha K B m p) δ
  returns : Growth.Returns b (Growth.both b (doubleBasis b (physical G ha)) p.c B)
    (readEnd b (doubleBasis b (physical G ha)) p.c B) G.toLinearMap q w β ε

variable {b T ht G ha B q α ω M r η ζ δ β ε}
  (t : Step b T ht G ha B q α ω M r η ζ δ β ε)

theorem Step.conj : (H J K X d B m t.p G ha).conj t.C = t.C' := by
  apply LinearMap.ext
  intro x
  rw [LinearEquiv.conj_apply_apply,t.comm,LinearEquiv.apply_symm_apply]

theorem Step.shift (j : ℕ) (hj : 0 < j) (hd : j < d) :
    Good (L J K d B m t.p ^ j) 2 := t.size.shift J K j hj hd

#print axioms Step.conj
#print axioms Step.shift
end OrbitRows.Splice.Geo.Assembly
