import OrbitGeoPorts

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build OrbitInsert Submodule
variable {J X Y : Type} {d c B : ℕ} [Fintype J]
    (b : Basis (J × Fin d) ℂ (X → ℂ))
    (f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ))

abbrev Dock (J Y : Type) (d c B : ℕ) := StageIndex J Y d c ⊕ Bank J (d*c) B

def readEnd (c B : ℕ) (k : Bool) :=
  (port b f c k).comp (crop _ (Bank J (d*c) B))

def putEnd (c B : ℕ) (k : Bool) :=
  (includeOld _ (Bank J (d*c) B)).comp
    ((includeOld Y (Extra (J × Bool) d c)).comp (send b f k))

def PortsFit (u : Basis (J × Fin (Length (d*c) B)) ℂ (Dock J Y d c B → ℂ)) : Prop :=
  (∀ a k, (tail u a 0).map (readEnd b f c B k) ≤ tail b a 0) ∧
  (∀ a k, (tail b a 0).map (putEnd b f c B k) ≤ tail u a 0)

omit [Fintype J] in
theorem read_put (k h : Bool) (v : X → ℂ) :
    readEnd b f c B k (putEnd b f c B h v) = if h = k then v else 0 := by
  change takeEnd b f k (send b f h v) = _
  suffices (takeEnd b f k).comp (send b f h) =
      (if h = k then LinearMap.id else (0 : Op X)) by
    by_cases e : h = k <;> simpa [e] using LinearMap.congr_fun this v
  apply b.ext
  rintro ⟨a,i⟩
  rw [LinearMap.comp_apply,send,Basis.constr_basis,takeEnd,Basis.constr_basis]
  split <;> rfl

theorem packed_read (s : Basis ((J × Bool) × Fin (d*c)) ℂ (StageIndex J Y d c → ℂ))
    (k : Bool) (a : J) (ok : ∀ h i, port b f c k (s ((a,h),i)) ∈ tail b a 0)
    (i : Fin (Length (d*c) B)) :
    readEnd b f c B k (packed s B (a,i)) ∈ tail b a 0 := by
  obtain ⟨p,hp⟩ := (arrange J (d*c) B).surjective (a,i)
  rcases p with ⟨⟨x,h⟩,j⟩ | ⟨x,j⟩
  · have eq : (x,atEnd B h j) = (a,i) := by cases h <;> exact hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [packed_end]
    exact ok h j
  change (x,atBank (d*c) B j) = (a,i) at hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
  rw [packed_bank,readEnd,LinearMap.comp_apply]
  have hz : crop _ (Bank J (d*c) B) (padBasis s _ (.inr (x,j))) = 0 := by
    rw [padBasis,Basis.map_apply]
    change (s.prod (Pi.basisFun ℂ _) (.inr (x,j))).1 = _
    rw [Basis.prod_apply_inr_fst]
  rw [hz,map_zero]
  exact zero_mem _

theorem ports_fit (C : J × Bool → ℂ) (ρ : ℂ) {g u : ℝ}
    (hg : 0 < g) (hr : 1 < ‖ρ‖) (hd : 0 < d) (hc : d+2 < c) (hu : 0 < u)
    (B : ℕ) {t : ℂ} (ht : t ≠ 0) :
    PortsFit b f (chain (packed (rows f C ρ hg hr hd hc hu) B) (breaks (d*c) B) ht) := by
  constructor
  · intro a k
    rw [same_tail,map_le_iff_le_comap]
    apply span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    exact packed_read b f _ k a (read_row b f C ρ hg hr hd hc hu a k) i
  intro a k
  rw [same_tail,map_le_iff_le_comap]
  apply span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  change putEnd b f c B k (b (a,i)) ∈ tail (packed (rows f C ρ hg hr hd hc hu) B) a 0
  rw [putEnd,LinearMap.comp_apply,LinearMap.comp_apply,send,Basis.constr_basis,
    ← rows_old f C ρ hg hr hd hc hu (a,k) i,← packed_end]
  exact mem_tail _ _ _ (Nat.zero_le _)

#print axioms read_put
#print axioms packed_read
#print axioms ports_fit
end OrbitRows.Splice.Geo
