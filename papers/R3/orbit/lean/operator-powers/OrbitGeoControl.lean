import OrbitGeoRetract
import OrbitRefPowerGeoLift

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build OrbitInsert
variable {J X Y : Type} [DecidableEq J] [Fintype J] [Fintype X]
  {d m l H : ℕ} (u : Basis (J × Fin d) ℂ (Y → ℂ)) (h : H+l = d)
  (q : Fin m → Rule J) (t : ℂ) (R : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ)) (G : Op X)

/-- Bounds on the actual correction, whose domain is only the new block.
Both readings are tested in old coordinates and after the old chart. -/
def SmallRead (s : ℂ) (β : ℝ) : Prop :=
  ∀ (I : Finset J) (k : Bool),
    let A := (R k).comp (repair u h q s t I)
    Bound (fun z => A (unitCol z)) (β/8) ∧
    Bound (fun z => G (A (unitCol z))) (β/8)

theorem choose_repair {β : ℝ} (hp : 0 < β) :
    ∃ s : ℝ, 0 < s ∧ SmallRead u h q t R G s β := by
  let A (p : (Finset J × Bool) × Bool) :=
    (if p.2 then G else LinearMap.id).comp ((R p.1.2).comp (repair u h q 1 t p.1.1))
  obtain ⟨s,hs,_,small⟩ := common_scale A (show 0 < β/8 by positivity)
  refine ⟨s,hs,?_⟩
  intro I k
  dsimp only
  rw [repair_scale]
  constructor
  · simpa only [A,Bool.false_eq_true,↓reduceIte,LinearMap.comp_apply,LinearMap.id_apply,
      LinearMap.smul_apply,map_smul] using small ((I,k),false)
  simpa only [A,↓reduceIte,LinearMap.comp_apply,LinearMap.smul_apply,map_smul]
    using small ((I,k),true)

variable [DecidableEq Y] [Fintype Y] [DecidableEq X]

def Writes (P : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (δ : ℝ)
    (C : Op (Y ⊕ Slots J m l))
    (p : Basis (J × Fin (d+m*l)) ℂ (Y ⊕ Slots J m l → ℂ)) : Prop :=
  ∃ E : Fin m → (X → ℂ) →ₗ[ℂ] (Y ⊕ Slots J m l → ℂ),
    (∀ r, Bound (fun x => E r (unitCol x)) δ) ∧
    (∀ r v, crop Y _ (E r v) = 0) ∧
    ∃ D : J → Fin m → (X → ℂ) →ₗ[ℂ] (Y ⊕ Slots J m l → ℂ),
      (∀ a r, LinearMap.range (D a r) ≤ tail p a 0) ∧
      ∀ r v, P v ∈ tail u (q r).src H →
        (C^H) (∑ a ∈ insert (q r).root (q r).others, D a r v) =
          includeOld Y _ (P v) + E r v

theorem choose_geometry (ht : t ≠ 0) (P : (X → ℂ) →ₗ[ℂ] (Y → ℂ))
    {β δ : ℝ} (hb : 0 < β) (hd : 0 < δ) :
    ∃ s η : ℝ, 0 < s ∧ 0 < η ∧ SmallRead u h q t R G s β ∧
      ∀ (C : Op (Y ⊕ Slots J m l))
        (p : Basis (J × Fin (d+m*l)) ℂ (Y ⊕ Slots J m l → ℂ)),
        (∀ a r i, ∃ v ∈ tail p a 0, (C^H) v = star u h q s t η a r i) →
        Writes (H := H) u q P δ C p := by
  obtain ⟨s,hs,small⟩ := choose_repair u h q t R G hb
  obtain ⟨η,he,_,E,hE,zero,lift⟩ := bounded_starlift u h q s t
    (Complex.ofReal_ne_zero.mpr hs.ne') ht (fun _ => P) hd
  refine ⟨s,η,hs,he,small,?_⟩
  intro C p hw
  exact ⟨E,hE,zero,lift C (fun a => tail p a 0) H hw⟩

#print axioms choose_repair
#print axioms choose_geometry
end OrbitRows.Splice.Geo
