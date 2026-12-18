import OrbitGrowthHead

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Growth
open Module Build OrbitInsert Finset JoinPrice
variable {J K X : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype X] [DecidableEq X] {d m : ℕ}

attribute [local instance] dockEq stepEq spaceEq

def Realized (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X) (ht : Extends b T)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)
    (B : ℕ) (q : Fin m → Rule (J ⊕ K)) (α ω : ℂ) (M : ℕ)
    (r η ζ δ β ε : ℝ) : Prop :=
  let f := doubleBasis b (physical G ha)
  let f' := doubleBasis b (auxiliary G ha)
  let T' := G.conj T
  let b₀ := Fintype.card (J × Bool)
  let I := Ico b₀ d
  let ok := fun (x : Bool → Op X) (N : ℝ) =>
    Admissible b T I x ∧ 0 ≤ N ∧ ∀ k, Good (x k) N
  ∃ hd : 0 < d, ∃ ρ : ℂ, 1 < ‖ρ‖ ∧ ‖ρ‖ ≤ 1+η ∧ ‖ρ‖^d ≤ 2 ∧
  ∃ R : ℝ, 2 < R ∧ ∃ c : ℕ, d+2 < c ∧ B < c ∧
  let L := refTail (J × Bool) d d c (fun j => d-j) ρ
  let S := degrees I b₀ c
  let P := (coeffMap (OrbitInsert.nodes (ι := J)) R c I).comp (readMap b hd)
  let H : Op (Space J K X d c B m) := paired (paired (paired (paired
    (physicalChange G ha).toLinearMap LinearMap.id) LinearMap.id) LinearMap.id) LinearMap.id
  let V : (Bool → Op X) → Op (Space J K X d c B m) := fun x =>
    paired (paired (paired (paired ((fromBasis b f T (paired T T') ht
      (physical_extends b G ha ht)).delta x) 0) 0) 0) 0
  let V' : (Bool → Op X) → Op (Space J K X d c B m) := fun x =>
    paired (paired (paired (paired ((fromBasis b f' T (paired T' T') ht
      (auxiliary_extends b G ha ht)).delta x) 0) 0) 0) 0
  (∀ j ∈ S, B < j ∧ j < d*c) ∧ Good L ‖ρ‖ ∧
  Dual b T T' (both b f c B) (readEnd b f c B) G.toLinearMap q
    (base J K d c B m T T' L) (base J K d c B m T' T' L) H α ω M r η ζ δ β ε S ok P V V'

/-- Entire ordinary step, including colour enlargement and the final affine
return. The two weights, both sizes and the coefficient map are chosen before
the admissible targets. No intermediate operator or geometric witness is input. -/
theorem complete (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X) (ht : Extends b T)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)
    (B : ℕ) (q : Fin m → Rule (J ⊕ K)) (α ω : ℂ) (M : ℕ)
    {r η ζ δ β ε : ℝ} (hd : 1 < d) (hab : ‖α‖+‖ω‖ ≤ 2) (hm : 0 < M)
    (hη : 0 < η) (hr : 1+η ≤ r) (maxr : r < 3/2) (h : Good T r) (h' : Good (G.conj T) r)
    (hz : 0 < ζ) (he : 0 < δ) (hb : 0 < β) (hw : 0 < ε) :
    Realized b T ht G ha B q α ω M r η ζ δ β ε := by
  let σ := min (ζ/4) (3/2-r)
  have hs : 0 < σ := lt_min (by positivity) (sub_pos.mpr maxr)
  have le : σ+2*σ ≤ ζ := by linarith [show σ ≤ ζ/4 from min_le_left _ _]
  have cap : r+σ ≤ 3/2 := by linarith [show σ ≤ 3/2-r from min_le_right _ _]
  have hd₀ : 0 < d := by omega
  obtain ⟨ρ,hρ,tiny,pow⟩ := slow_weight d hη
  obtain ⟨R,hR,c,hc,bc,deg,gl,C,C',w,w',t,t',chart,_,low,low',rel,lift⟩ :=
    ordinary b T hd₀ ht G ha ρ hρ B q he hs hb hw
  unfold Realized
  intro f f' T' b₀ I ok
  refine ⟨hd₀,ρ,hρ,tiny,pow,R,hR,c,hc,bc,?_⟩
  intro L S P H V V'
  have hl := Bound.mono gl (tiny.trans hr)
  have nn : 0 ≤ r := by linarith
  obtain ⟨lt,ge⟩ := depth_lt hd₀ hc B m
  refine ⟨deg,gl,dual b T T' _ _ _ q _ _ H α ω M r η ζ δ β ε S ok P V V'
    hd (lt.le.trans ge) hab hm hη he hw hs le hr cap (base_good nn h h' hl)
    (base_good nn h' h' hl) (head J K X d c B m) (head_units b G ha K c B m)
    (head_action b G ha T T' L) (head_action b G ha T' T' L) ?_
    t t' chart low low' rel ?_ ?_⟩
  · intro j hj
    exact mem_range.mpr ((deg j hj).2.trans_le ge)
  · rintro x N ⟨hx,hn,hu⟩
    obtain ⟨cost,err,_⟩ := lift x hx N hn hu
    exact ⟨hn,cost,err⟩
  rintro x N ⟨hx,hn,hu⟩
  obtain ⟨cost,_,err⟩ := lift x hx N hn hu
  exact ⟨hn,cost,err⟩

#print axioms complete
#check @complete
end OrbitRows.Splice.Geo.Growth
