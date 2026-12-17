import OrbitLanePhysical

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build OrbitInsert Finset JoinInterpolation JoinPrice
attribute [local instance] dockDec writerDec
variable {J X : Type} {d m : ℕ} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]

/-- After the dimension is fixed, any finite collection of supported
targets can be met on the same layer as the common sparse polynomial,
the two stable frames and all ideal retractions. -/
def PureSpec (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X)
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
    ∀ (ι : Type) [Fintype ι] (w : ι → Target b ideals (front b f c B m)),
    ∃ t s : ℝ, 0 < t ∧ 0 < s ∧ SmallRead u len q t F G.toLinearMap s β ∧
    ∃ C C' : Op (U ⊕ V),
    ∃ p p' : Basis (J × Fin (Length n B+m*(n+2))) ℂ (U ⊕ V → ℂ),
      Extends p C ∧ Extends p' C' ∧
      (∀ i, K (p i) = p' i) ∧ (∀ v, K (C v) = C' (K v)) ∧
      Stable C (paired (paired (paired D L) 0) 0) d ζ ∧
      Stable C' (paired (paired (paired D' L) 0) 0) d ζ ∧
      (∀ j, (tail b j 0).map (diagonalIn b f c B m (n+2)) ≤ tail p j 0) ∧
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

theorem pure_writes [Nonempty X] (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X)
    (hd : 0 < d) (ht : Extends b T)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)
    (ρ : ℂ) (hr : 1 < ‖ρ‖) (B : ℕ) (ideals : Finset J → Prop) (empty : ideals ∅)
    (q : Fin m → Rule J) (hq : CompleteRules ideals q)
    {δ ζ β : ℝ} (he : 0 < δ) (hz : 0 < ζ) (hb : 0 < β) :
    PureSpec b T hd ht G ha ρ B ideals q δ ζ β := by
  unfold PureSpec
  intro f f' D D' b₀ I
  obtain ⟨R,hR,c,hc,bc,deg,gl,len,u,u',fit,_,chart,last,t,ht₀,next⟩ :=
    writing_layer b T hd ht f f' D D' (physical_extends b G ha ht)
      (auxiliary_extends b G ha ht) ρ hr B q he hz
  refine ⟨R,hR,c,hc,bc,?_⟩
  intro L S P n H U V F K
  refine ⟨deg,gl,len,u,?_⟩
  intro ι inst w
  have hn₀ : 0 < d*c := Nat.mul_pos hd (by omega)
  obtain ⟨ε,hw,run⟩ := serve (c := c) (B := B) b empty q hq f w hn₀
  obtain ⟨s,η,hs,hη,small,write⟩ := choose_geometry u len q t F G.toLinearMap
    (Complex.ofReal_ne_zero.mpr ht₀.ne') (putEnd b f c B true) hb hw
  have nz := Complex.ofReal_ne_zero.mpr hη.ne'
  obtain ⟨C,C',p,p',e,e',matchB,conj,low,low',tails,deep,poly⟩ := next s η nz
  have eq : (extend V u u').toLinearMap = K :=
    extend_chart u u' _ (chart (physicalChange G ha).toLinearMap (physical_change_basis b G ha))
  refine ⟨t,s,ht₀,hs,small,C,C',p,p',e,e',?_,?_,low,low',?_,?_,
    fun j => (deep j).1,?_,?_,poly⟩
  · rw [← eq]
    exact matchB
  · rw [← eq]
    exact conj
  · rintro j _ ⟨x,hx,rfl⟩
    exact keep_tail _ u _ (frame_main u len q s t nz) p (fun a k => (tails a k).1) j 0
      ((tail u j 0).add_mem (fit.2 j false ⟨x,hx,rfl⟩) (fit.2 j true ⟨x,hx,rfl⟩))
  · exact fun A hA => back_colours b q s t f u len fit nz p (fun j k => (tails j k).1) A
      (hq.1 A hA)
  · have hn : 1 < n := (show 1 < c by omega).trans_le (Nat.le_mul_of_pos_left _ hd)
    have hk : n ≤ H := by dsimp only [H]; omega
    exact fun j => front_lane u len q s t nz p (fun a i => (tails a i).1) e hk
      (F false) j _ (fit.1 j false) (deep j).1 (deep j).2.2
  apply run C p e (output_of_end b f q u last (write C p (fun j => (deep j).2.2)))
    (fun j => (deep j).1)
  have hn : 1 < n := (show 1 < c by omega).trans_le (Nat.le_mul_of_pos_left _ hd)
  have hk : n ≤ H := by dsimp only [H]; omega
  exact fun j => front_lane u len q s t nz p (fun a i => (tails a i).1) e hk
    (F false) j _ (fit.1 j false) (deep j).1 (deep j).2.2

#print axioms pure_writes
#check @pure_writes
end OrbitRows.Splice.Geo
