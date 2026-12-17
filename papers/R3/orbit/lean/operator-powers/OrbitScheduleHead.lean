import OrbitScheduleRounds
import OrbitHeadPalette

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Schedule
open Module OrbitRows OrbitRows.Splice OrbitRows.Splice.Geo OrbitClosed Finset
variable {P : Type} [SemilatticeSup P] [OrderBot P]

theorem pass_section {J K X Y : Type} [Fintype J] [Fintype K] {d e : ℕ}
    (L : Labels P J) (R : Labels P K)
    (b : Basis (J × Fin d) ℂ (X → ℂ)) (w : Basis (K × Fin e) ℂ (Y → ℂ))
    (A : (X → ℂ) →ₗ[ℂ] (Y → ℂ))
    (keep : ∀ i, ∃ j, R.label j = L.label i ∧ (tail b i 0).map A ≤ tail w j 0)
    (I : Idl P) : (sectionOf L.label b I).map A ≤ sectionOf R.label w I := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply colours_le
  intro i hi
  obtain ⟨j,eq,h⟩ := keep i
  have hj : j ∈ marks R.label I := by
    rw [mark_iff,eq]
    exact (mark_iff _ _ _).mp hi
  exact Submodule.map_le_iff_le_comap.mp (h.trans (colour_le w hj 0))

variable (m : ℕ → ℕ) (f : ℕ → Positive P)

def active (n : ℕ) := atLevel f (completed m) n

theorem trace_mono : Monotone (fun n => univ.map (active m f n).marks.label) := by
  intro n k h i hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  have sub := seen_mono f (increases m h)
  obtain ⟨l,eq⟩ := sub ⟨j,rfl⟩
  exact mem_map.mpr ⟨l,mem_univ _,eq⟩

theorem trace_full (hm : StrictMono m) (surj : Function.Surjective f)
    (p : P) (hp : p ≠ ⊥) : ∃ n, p ∈ univ.map (active m f n).marks.label := by
  obtain ⟨n,j,hj⟩ := (all_levels f surj (cofinal m hm) p hp).exists
  exact ⟨n,mem_map.mpr ⟨j,mem_univ _,hj⟩⟩

def palette {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    (hm : StrictMono m) (surj : Function.Surjective f) (a : Windows X)
    (b : ∀ n, Basis ((active m f n).J × Fin (a.d n)) ℂ (X n → ℂ))
    (acts : ∀ n, Build.Extends (b n) (a.T n))
    (keep : ∀ n i, ∃ j, (active m f (n+1)).marks.label j = (active m f n).marks.label i ∧
      (tail (b n) i 0).map (link (a.i n) (a.i (n+1))) ≤ tail (b (n+1)) j 0) :
    a.Palette (fun n => (active m f n).J) P where
  label n := (active m f n).marks.label
  nonzero n := (active m f n).marks.nonzero
  grow := trace_mono m f
  full := trace_full m f hm surj
  basis := b
  acts := acts
  inc n := pass_section _ _ _ _ _ (keep n)

#print axioms pass_section
#print axioms trace_mono
#print axioms trace_full
#check @palette
end OrbitSeq.Schedule
