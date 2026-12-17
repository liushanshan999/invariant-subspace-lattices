import OrbitGaugeFit

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open OrbitSeq OrbitField Module Finset
variable {X Y Z J K : Type} {d l : ℕ} {b : Basis (J × Fin d) ℂ (X → ℂ)}
    {t : Basis (K × Fin l) ℂ (Y → ℂ)}

/-- The finite table keeps actual transported vectors, not a bound on
the coefficients of all future expressions in later chain bases. -/
structure Menu (b : Basis (J × Fin d) ℂ (X → ℂ)) where
  items : Finset (J × (X → ℂ))
  pure : ∀ j v, (j,v) ∈ items → v ∈ tail b j 0
  full : ∀ j i, (j,b (j,i)) ∈ items

def Menu.first [Fintype J] (b : Basis (J × Fin d) ℂ (X → ℂ)) : Menu b := by
  classical
  refine ⟨univ.image (fun i : J × Fin d => (i.1,b i)),?_,?_⟩
  · intro j v hv
    obtain ⟨⟨k,i⟩,_,eq⟩ := mem_image.mp hv
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact mem_tail _ _ _ (Nat.zero_le _)
  exact fun j i => mem_image.mpr ⟨(j,i),mem_univ _,rfl⟩

theorem Menu.next [Fintype K] (table : Menu b) (e : ((X ⊕ X) ⊕ Z) ≃ Y)
    (f : J → K) (keep : ∀ j, (tail b j 0).map (oldAt e) ≤ tail t (f j) 0) :
    ∃ next : Menu t, ∀ j v, (j,v) ∈ table.items → (f j,oldAt e v) ∈ next.items := by
  classical
  let fresh := Menu.first t
  let move := fun i : J × (X → ℂ) => (f i.1,oldAt e i.2)
  refine ⟨⟨fresh.items ∪ table.items.image move,?_,fun j i =>
    mem_union_left _ (fresh.full j i)⟩,fun j v h =>
    mem_union_right _ (mem_image.mpr ⟨(j,v),h,rfl⟩)⟩
  intro k y hy
  rcases mem_union.mp hy with h|h
  · exact fresh.pure _ _ h
  obtain ⟨⟨j,v⟩,hv,eq⟩ := mem_image.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact keep j ⟨v,table.pure _ _ hv,rfl⟩

theorem finite_max {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i ∈ s, f i ≤ M := by
  let g := fun i => max (f i) 0
  have hn : ∀ i ∈ s, 0 ≤ g i := fun _ _ => le_max_right _ _
  exact ⟨∑ i ∈ s, g i,sum_nonneg hn,fun i hi =>
    (le_max_left _ _).trans (single_le_sum hn hi)⟩

variable [Fintype X]

theorem Menu.bound (table : Menu b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j v, (j,v) ∈ table.items → ‖v‖ ≤ M := by
  obtain ⟨M,hm,le⟩ := finite_max table.items (fun i => ‖i.2‖)
  exact ⟨M,hm,fun j v => le (j,v)⟩

variable [Fintype Y]

def Serves (table : Menu b) (P : Finset J → Prop) (L : ℝ)
    (e : ((X ⊕ X) ⊕ Z) ≃ Y) (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ))
    {a : ℂ} (ha : a ≠ 0) (H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ))
    (F : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ))
    (t : Basis (K × Fin l) ℂ (Y → ℂ)) (W : Op Y) (B : ℕ) (r ε N : ℝ) : Prop :=
  ∀ j v, (j,v) ∈ table.items → ∀ (p : Scale) (w : ℝ), ‖w‖ ≤ 1 → ∀ g, Signal b P j L g →
    ∃ V, Box t W B V N (2*r) ∧
      Both p H (fun z => (pulse p r w (F false) g z : ℂ) • pairAt e G ha 0 v - V z z) ε

#print axioms Menu.next
#print axioms finite_max
#print axioms Menu.bound
#check @Serves
end OrbitRows.Splice.Geo.Carry
