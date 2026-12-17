import OrbitLaneTasks

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build OrbitInsert Finset JoinInterpolation JoinPrice
attribute [local instance] dockDec writerDec
variable {J X : Type} {d m : ℕ} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]

/-- After the dimension is fixed, any finite collection of supported
targets can be met on the same layer as the common sparse polynomial,
the two stable frames and all ideal retractions. -/
def PhysicalSpec (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X)
    (hd : 0 < d) (ht : Extends b T)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)
    (ρ : ℂ) (B : ℕ) (ideals : Finset J → Prop)
    (q : Fin m → Rule J)
    (δ ζ β : ℝ) : Prop :=
    let f := doubleBasis b (physical G ha)
    let f' := doubleBasis b (auxiliary G ha)
    let D := paired T (G.conj T)
    let D' := paired (G.conj T) (G.conj T)
    let b₀ := Fintype.card (J × Bool)
    let I := Ico b₀ d
    ∃ R : ℝ, 2 < R ∧ ∃ c : ℕ, d+2 < c ∧ B < c ∧
    let L := refTail (J × Bool) d d c (fun j => d-j) ρ
    let S := degrees I b₀ c
    let P := (coeffMap (OrbitInsert.nodes (ι := J)) R c I).comp (readMap b hd)
    let n := d*c
    let H := B+2*(n-1)
    let U := Dock J (X ⊕ X) d c B
    let V := Slots J m (n+2)
    let F := readEnd b f c B
    let K : Op (U ⊕ V) := paired (paired (paired (physicalChange G ha).toLinearMap
      LinearMap.id) LinearMap.id) LinearMap.id
    (∀ j ∈ S, B < j ∧ j < n) ∧ Good L ‖ρ‖ ∧
    ∃ len : H+(n+2) = Length n B,
    ∃ u : Basis (J × Fin (Length n B)) ℂ (U → ℂ),
    ∀ (k : ℕ) (w : Fin k → Target b ideals (front b f c B m)),
    ∃ t s : ℝ, 0 < t ∧ 0 < s ∧ SmallRead u len q t F G.toLinearMap s β ∧
    ∃ C C' : Op (U ⊕ V),
    ∃ p p' : Basis (J × Fin (Length n B+m*(n+2))) ℂ (U ⊕ V → ℂ),
      Extends p C ∧ Extends p' C' ∧
      (∀ i, K (p i) = p' i) ∧ (∀ v, K (C v) = C' (K v)) ∧
      Stable C (paired (paired (paired D L) 0) 0) d ζ ∧
      Stable C' (paired (paired (paired D' L) 0) 0) d ζ ∧
      (∀ A, ideals A →
        (colours b A 0).map (diagonalIn b f c B m (n+2)) ≤ colours p A 0 ∧
        ∀ k, (colours p A 0).map (back b f u len q s t A k) = colours b A 0) ∧
      (∀ j, ∀ v ∈ tail p j 0, F false (crop U V ((C^n) v)) = 0) ∧
      (∀ j, ∀ v ∈ tail p j 0, F false (crop U V v) ∈ tail b j 0) ∧
      (∀ i, delivered (c := c) (B := B) (m := m) b ideals f C p (w i)) ∧
      ∀ x : Bool → Op X, Admissible b T I x →
      ∀ M : ℝ, 0 ≤ M → (∀ k, Good (x k) M) →
        let cost := ∑ j ∈ S, ‖P x j‖
        cost ≤ M * (δ/4/2) ∧
        Good ((∑ j ∈ S, P x j • C^j) -
          paired (paired (paired ((fromBasis b f T D ht (physical_extends b G ha ht)).delta x)
            0) 0) 0) (M*δ-cost) ∧
        Good ((∑ j ∈ S, P x j • C'^j) -
          paired (paired (paired ((fromBasis b f' T D' ht (auxiliary_extends b G ha ht)).delta x)
            0) 0) 0) (M*δ-cost)

theorem physical_writes [Nonempty X] (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X)
    (hd : 0 < d) (ht : Extends b T)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)
    (ρ : ℂ) (hr : 1 < ‖ρ‖) (B : ℕ) (ideals : Finset J → Prop) (empty : ideals ∅)
    (q : Fin m → Rule J) (hq : CompleteRules ideals q)
    {δ ζ β : ℝ} (he : 0 < δ) (hz : 0 < ζ) (hb : 0 < β) :
    PhysicalSpec b T hd ht G ha ρ B ideals q δ ζ β := by
  unfold PhysicalSpec
  have stage := writer b T hd ht G ha ρ hr B q he hz hb
  dsimp only at stage ⊢
  obtain ⟨R,hR,c,hc,bc,deg,gl,len,u,next⟩ := stage
  refine ⟨R,hR,c,hc,bc,?_⟩
  refine ⟨deg,gl,len,u,?_⟩
  intro k w
  have hn : 0 < d*c := Nat.mul_pos hd (by omega)
  obtain ⟨ε,hε,run⟩ := serve (c := c) (B := B) b empty q hq
    (doubleBasis b (physical G ha)) w hn
  obtain ⟨t,s,ht₀,hs,small,C,C',p,p',e,e',matchB,conj,low,low',backward,kill,pres,out,poly⟩ :=
    next ε hε
  exact ⟨t,s,ht₀,hs,small,C,C',p,p',e,e',matchB,conj,low,low',
    fun A hA => backward A (hq.1 A hA),kill,pres,run C p e out kill pres,poly⟩

theorem finite_writing [Nonempty X] (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X)
    (hd : 0 < d) (ht : Extends b T)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)
    (ρ : ℂ) (hr : 1 < ‖ρ‖) (B : ℕ) (ideals : Finset J → Prop) (empty : ideals ∅)
    {δ ζ β : ℝ} (he : 0 < δ) (hz : 0 < ζ) (hb : 0 < β) :
    ∃ m : ℕ, ∃ q : Fin m → Rule J, CompleteRules ideals q ∧
      PhysicalSpec b T hd ht G ha ρ B ideals q δ ζ β := by
  obtain ⟨m,q,hq⟩ := make_rules ideals
  exact ⟨m,q,hq,physical_writes b T hd ht G ha ρ hr B ideals empty q hq he hz hb⟩

#print axioms physical_writes
#print axioms finite_writing
#check @physical_writes
#check @finite_writing
#print PhysicalSpec
end OrbitRows.Splice.Geo
