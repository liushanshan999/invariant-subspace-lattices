import OrbitGeoOutput
import OrbitSpliceGeoLift

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build OrbitInsert Finset JoinInterpolation JoinPrice

variable {J X : Type} {d m : ℕ} [Fintype J] [DecidableEq J]
  [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
theorem front_lane {Y : Type} [Fintype Y] [DecidableEq Y] {n k H l : ℕ}
    (u : Basis (J × Fin n) ℂ (Y → ℂ)) (len : H+l = n) (q : Fin m → Rule J)
    (s t : ℂ) {η : ℂ} (he : η ≠ 0)
    (p : Basis (J × Fin (n+m*l)) ℂ (Y ⊕ Slots J m l → ℂ))
    (same : ∀ a j, tail p a j = tail (flatBasis (frame u len q s t he)) a j)
    {C : Op (Y ⊕ Slots J m l)} (hc : Extends p C) (hk : k ≤ H)
    (F : (Y → ℂ) →ₗ[ℂ] (X → ℂ)) (a : J) (L : Submodule ℂ (X → ℂ))
    (old : (tail u a 0).map F ≤ L)
    (zero : ∀ v ∈ tail p a 0, F (crop _ _ ((C^k) v)) = 0)
    (deep : ∀ r i, ∃ v ∈ tail p a 0, (C^H) v = star u len q s t η a r i)
    (v : Y ⊕ Slots J m l → ℂ) (hv : v ∈ tail p a 0) : F (crop _ _ v) ∈ L := by
  have add : (colours p {a} 0).map (F.comp (crop _ _)) ≤ L := by
    apply read_colours u len q s t he p same
    · intro j hj i
      rw [mem_singleton] at hj
      subst j
      exact old ⟨_,mem_tail u a i (Nat.zero_le _),rfl⟩
    intro j hj r i
    rw [mem_singleton] at hj
    subst j
    obtain ⟨w,hw,eq⟩ := deep r i
    have hm : star u len q s t η a r i ∈ tail p a k := by
      apply tail_mono p a hk
      have hmap := tail_map p C hc a 0 H
      rw [zero_add] at hmap
      rw [← hmap]
      exact ⟨_,hw,eq⟩
    rw [← zero_add k,← tail_map p C hc] at hm
    obtain ⟨x,hx,h⟩ := hm
    rw [← h,LinearMap.comp_apply,zero x hx]
    exact L.zero_mem
  exact add ⟨v,colour_le p (mem_singleton_self a) 0 hv,rfl⟩

local instance dockDec (d c B : ℕ) : DecidableEq (Dock J (X ⊕ X) d c B) :=
  letI : DecidableEq (StageIndex J (X ⊕ X) d c) := inferInstance
  letI : DecidableEq (Bank J (d*c) B) := inferInstance
  inferInstance

local instance writerDec (d c B m : ℕ) :
    DecidableEq (Dock J (X ⊕ X) d c B ⊕ Slots J m (d*c+2)) :=
  letI : DecidableEq (Dock J (X ⊕ X) d c B) := dockDec d c B
  letI : DecidableEq (Slots J m (d*c+2)) := inferInstance
  inferInstance

/-- The size and the two old readings are fixed before the target error
is specified. In particular that error can depend on the new dimension. -/
theorem writer (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X)
    (hd : 0 < d) (ht : Extends b T)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)
    (ρ : ℂ) (hr : 1 < ‖ρ‖) (B : ℕ) (q : Fin m → Rule J)
    {δ ζ β : ℝ} (he : 0 < δ) (hz : 0 < ζ) (hb : 0 < β) :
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
    ∀ ε : ℝ, 0 < ε →
    ∃ t s : ℝ, 0 < t ∧ 0 < s ∧ SmallRead u len q t F G.toLinearMap s β ∧
    ∃ C C' : Op (U ⊕ V),
    ∃ p p' : Basis (J × Fin (Length n B+m*(n+2))) ℂ (U ⊕ V → ℂ),
      Extends p C ∧ Extends p' C' ∧
      (∀ i, K (p i) = p' i) ∧ (∀ v, K (C v) = C' (K v)) ∧
      Stable C (paired (paired (paired D L) 0) 0) d ζ ∧
      Stable C' (paired (paired (paired D' L) 0) 0) d ζ ∧
      (∀ A, Respects q A →
        (colours b A 0).map (diagonalIn b f c B m (n+2)) ≤ colours p A 0 ∧
        ∀ k, (colours p A 0).map (back b f u len q s t A k) = colours b A 0) ∧
      (∀ j, ∀ v ∈ tail p j 0, F false (crop U V ((C^n) v)) = 0) ∧
      (∀ j, ∀ v ∈ tail p j 0, F false (crop U V v) ∈ tail b j 0) ∧
      Output b f q c B (n+2) H ε C p ∧
      ∀ x : Bool → Op X, Admissible b T I x →
      ∀ M : ℝ, 0 ≤ M → (∀ k, Good (x k) M) →
        let cost := ∑ j ∈ S, ‖P x j‖
        cost ≤ M * (δ/4/2) ∧
        Good ((∑ j ∈ S, P x j • C^j) -
          paired (paired (paired ((fromBasis b f T D ht (physical_extends b G ha ht)).delta x)
            0) 0) 0) (M*δ-cost) ∧
        Good ((∑ j ∈ S, P x j • C'^j) -
          paired (paired (paired ((fromBasis b f' T D' ht (auxiliary_extends b G ha ht)).delta x)
            0) 0) 0) (M*δ-cost) := by
  intro f f' D D' b₀ I
  obtain ⟨R,hR,c,hc,bc,deg,gl,len,u,u',fit,_,chart,last,t,ht₀,next⟩ :=
    writing_layer b T hd ht f f' D D' (physical_extends b G ha ht)
      (auxiliary_extends b G ha ht) ρ hr B q he hz
  refine ⟨R,hR,c,hc,bc,?_⟩
  intro L S P n H U V F K
  refine ⟨deg,gl,len,u,?_⟩
  intro ε hw
  obtain ⟨s,η,hs,hη,small,write⟩ := choose_geometry u len q t F G.toLinearMap
    (Complex.ofReal_ne_zero.mpr ht₀.ne') (putEnd b f c B true) hb hw
  have nz := Complex.ofReal_ne_zero.mpr hη.ne'
  obtain ⟨C,C',p,p',e,e',matchB,conj,low,low',tails,deep,poly⟩ := next s η nz
  have eq : (extend V u u').toLinearMap = K :=
    extend_chart u u' _ (chart (physicalChange G ha).toLinearMap (physical_change_basis b G ha))
  refine ⟨t,s,ht₀,hs,small,C,C',p,p',e,e',?_,?_,low,low',?_,
    fun j => (deep j).1,?_,?_,poly⟩
  · rw [← eq]
    exact matchB
  · rw [← eq]
    exact conj
  · exact back_colours b q s t f u len fit nz p (fun j k => (tails j k).1)
  · have hn : 1 < n := (show 1 < c by omega).trans_le (Nat.le_mul_of_pos_left _ hd)
    have hk : n ≤ H := by dsimp only [H]; omega
    exact fun j => front_lane u len q s t nz p (fun a i => (tails a i).1) e hk
      (F false) j _ (fit.1 j false) (deep j).1 (deep j).2.2
  exact output_of_end b f q u last (write C p (fun j => (deep j).2.2))

#print axioms front_lane
#print axioms writer
#check @writer
end OrbitRows.Splice.Geo
