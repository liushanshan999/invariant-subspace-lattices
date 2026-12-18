import OrbitGeoControl
import OrbitPhysical

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Submodule Build OrbitInsert
variable {J X Y : Type} {d m c B H l : ℕ} [Fintype J]
  (b : Basis (J × Fin d) ℂ (X → ℂ))
  (f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ))

omit [Fintype J] in
theorem end_deep
    (u : Basis (J × Fin (Length (d*c) B)) ℂ (Dock J Y d c B → ℂ))
    (last : ∀ a i, includeOld _ (Bank J (d*c) B)
      (includeOld Y _ (f ((a,true),i))) ∈ tail u a H)
    (a : J) : (tail b a 0).map (putEnd b f c B true) ≤ tail u a H := by
  apply map_le_iff_le_comap.mpr
  apply span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  change putEnd b f c B true (b (a,i)) ∈ tail u a H
  rw [putEnd,LinearMap.comp_apply,LinearMap.comp_apply,send,Basis.constr_basis]
  exact last a i

omit [Fintype J] in
theorem physical_in (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)
    (c B m l : ℕ) (v : X → ℂ) :
    diagonalIn b (doubleBasis b (physical G ha)) c B m l v =
      includeOld _ _ (includeOld _ _ (includeOld _ _ (includeOld X X v))) := by
  rw [diagonalIn,LinearMap.comp_apply,LinearMap.add_apply,putEnd,putEnd]
  simp only [LinearMap.comp_apply,← map_add,double_sum,physical_diagonal]

variable [DecidableEq J] [Fintype X] [DecidableEq X] (q : Fin m → Rule J)

def Output [Fintype Y] (c B l H : ℕ) (δ : ℝ) (C : Op (Dock J Y d c B ⊕ Slots J m l))
    (p : Basis (J × Fin (Length (d*c) B+m*l)) ℂ (Dock J Y d c B ⊕ Slots J m l → ℂ)) :
    Prop :=
  ∃ E : Fin m → (X → ℂ) →ₗ[ℂ] (Dock J Y d c B ⊕ Slots J m l → ℂ),
    (∀ r, Bound (fun x => E r (unitCol x)) δ) ∧
    (∀ r v, crop _ _ (E r v) = 0) ∧
    ∃ D : J → Fin m → (X → ℂ) →ₗ[ℂ] (Dock J Y d c B ⊕ Slots J m l → ℂ),
      (∀ a r, LinearMap.range (D a r) ≤ tail p a 0) ∧
      ∀ r, ∀ v ∈ tail b (q r).src 0,
        (C^H) (∑ a ∈ insert (q r).root (q r).others, D a r v) =
          includeOld _ _ (putEnd b f c B true v) + E r v

theorem output_of_end [Fintype Y] {δ : ℝ}
    (u : Basis (J × Fin (Length (d*c) B)) ℂ (Dock J Y d c B → ℂ))
    (last : ∀ a i, includeOld _ (Bank J (d*c) B)
      (includeOld Y _ (f ((a,true),i))) ∈ tail u a H)
    {C : Op (Dock J Y d c B ⊕ Slots J m l)}
    {p : Basis (J × Fin (Length (d*c) B+m*l)) ℂ (Dock J Y d c B ⊕ Slots J m l → ℂ)}
    (hw : Writes (H := H) u q (putEnd b f c B true) δ C p) :
    Output b f q c B l H δ C p := by
  obtain ⟨E,bound,zero,D,range,hit⟩ := hw
  exact ⟨E,bound,zero,D,range,fun r v hv =>
    hit r v (end_deep b f u last _ ⟨v,hv,rfl⟩)⟩

#print axioms end_deep
#print axioms physical_in
#print axioms output_of_end
end OrbitRows.Splice.Geo
