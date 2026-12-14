import OrbitWriterTargets
import OrbitWriterBound
import OrbitHeadTrace
import OrbitGrowthTransition

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Writer
open OrbitSeq OrbitClosed Module OrbitInsert Build Carry
attribute [local instance] dockDec writerDec sideEq

abbrev floorBand (J : Type) [Fintype J] := Fintype.card (J × Bool)

variable {J X P : Type} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    [SemilatticeSup P] [OrderBot P] {d n : ℕ} {b : Basis (J × Fin d) ℂ (X → ℂ)}
    {G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)} {a : ℂ} {ha : a ≠ 0}
    {table : Menu b} {C A R β : ℝ}

/-- One writing step with fixed colour set, both matrix estimates, and
the same finite interpolation for every future choice of the scale. -/
structure Step (T : Op X) (p₀ : Prepay table G ha n C A R β)
    (l : J ↪ P) (m : ℕ) (r ζ ℓ : ℝ) where
  c : ℕ
  ρ : ℂ
  W : Op (Y J X d c (floorBand J) m)
  Waux : Op (Y J X d c (floorBand J) m)
  t : Basis (J × Fin (sizeOfStep d c (floorBand J) m)) ℂ (Y J X d c (floorBand J) m → ℂ)
  tAux : Basis (J × Fin (sizeOfStep d c (floorBand J) m)) ℂ (Y J X d c (floorBand J) m → ℂ)
  ext : Extends t W
  ext' : Extends tAux Waux
  conj : (H G ha c (floorBand J) m J d).conj W = Waux
  grow : d < sizeOfStep d c (floorBand J) m
  gap : floorBand J + 2 < sizeOfStep d c (floorBand J) m
  good : Good W (r+ζ)
  good' : Good Waux (r+ζ)
  low : Stable W (diag (route J X d c (floorBand J) m) T (G.conj T)
    (L J d c (floorBand J) m ρ)) d ζ
  low' : Stable Waux (diag (route J X d c (floorBand J) m) (G.conj T) (G.conj T)
    (L J d c (floorBand J) m ρ)) d ζ
  shift : ∀ j : ℕ, 0 < j → j < d → Good (L J d c (floorBand J) m ρ ^ j) 2
  pure : ∀ j, (tail b j 0).map (oldAt (route J X d c (floorBand J) m)) ≤ tail t j 0
  keep : ∀ I, (sectionOf l b I).map (oldAt (route J X d c (floorBand J) m)) ≤ sectionOf l t I
  fix : ∀ (I : Idl P) k, ∃ E,
    Repair.Control G.toLinearMap (H G ha c (floorBand J) m J d) E (β/2) ∧
    (∀ x, E (oldAt (route J X d c (floorBand J) m) x) = 0) ∧
    (sectionOf l t I).map (F b G ha c (floorBand J) m k + E) ≤ sectionOf l b I
  run : ∃ A', 0 ≤ A' ∧ Advances table (Set.range (marks l)) ℓ True
    (route J X d c (floorBand J) m) G ha (H G ha c (floorBand J) m J d)
    (F b G ha c (floorBand J) m) t T W (floorBand J) (floorBand J) n A R A' (2*p₀.r) β

#check @Step
end OrbitRows.Splice.Geo.Writer
