import OrbitSpliceGeoBounds

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build OrbitInsert Finset JoinInterpolation JoinPrice

variable {J X Y : Type} {d m : ℕ} [Fintype J] [DecidableEq J]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The intermediate index has two nested sums and a subtype. -/
local instance layerDec (d c B : ℕ) :
    DecidableEq (StageIndex J Y d c ⊕ Bank J (d*c) B) :=
  letI : DecidableEq (StageIndex J Y d c) := inferInstance
  letI : DecidableEq (Bank J (d*c) B) := inferInstance
  inferInstance

local instance finalDec (d c B m : ℕ) :
    DecidableEq ((StageIndex J Y d c ⊕ Bank J (d*c) B) ⊕ Slots J m (d*c+2)) :=
  letI : DecidableEq (StageIndex J Y d c ⊕ Bank J (d*c) B) := layerDec d c B
  letI : DecidableEq (Slots J m (d*c+2)) := inferInstance
  inferInstance

/-- The same finite extension gives the low powers, the common sparse
interpolant and the writing depth after both sorts of cuts are linked.
The two geometric scales are still free after the dimension is known. -/
theorem writing_layer (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X)
    (hd : 0 < d) (ht : Extends b T)
    (f f' : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ)) (D D' : Op Y)
    (hf : Extends f D) (hf' : Extends f' D')
    (ρ : ℂ) (hr : 1 < ‖ρ‖) (B : ℕ) (q : Fin m → Rule J)
    {δ ζ : ℝ} (he : 0 < δ) (hz : 0 < ζ) :
    let b₀ := Fintype.card (J × Bool)
    let I := Ico b₀ d
    ∃ R : ℝ, 2 < R ∧ ∃ c : ℕ, d+2 < c ∧ B < c ∧
    let L := refTail (J × Bool) d d c (fun j => d-j) ρ
    let S := degrees I b₀ c
    let P := (coeffMap (OrbitInsert.nodes (ι := J)) R c I).comp (readMap b hd)
    let n := d*c
    let H := B+2*(n-1)
    let Z := Bank J n B
    let U := StageIndex J Y d c
    let V := Slots J m (n+2)
    let F := (firstRead b f c).comp (crop U Z)
    (∀ j ∈ S, B < j ∧ j < n) ∧ Good L ‖ρ‖ ∧
    ∃ len : H+(n+2) = Length n B,
    ∃ u u' : Basis (J × Fin (Length n B)) ℂ (U ⊕ Z → ℂ),
      PortsFit b f u ∧ PortsFit b f' u' ∧
      ChartsFit f f' u u' ∧
      (∀ a i, includeOld U Z (includeOld Y _ (f ((a,true),i))) ∈ tail u a H) ∧
      ∃ t : ℝ, 0 < t ∧ ∀ s η : ℂ, ∀ hη : η ≠ 0,
        let G := extend V u u'
        ∃ C C' : Op ((U ⊕ Z) ⊕ V),
        ∃ p p' : Basis (J × Fin (Length n B+m*(n+2))) ℂ ((U ⊕ Z) ⊕ V → ℂ),
          Extends p C ∧ Extends p' C' ∧
          (∀ i, G (p i) = p' i) ∧ (∀ v, G (C v) = C' (G v)) ∧
          Stable C (paired (paired (paired D L) 0) 0) d ζ ∧
          Stable C' (paired (paired (paired D' L) 0) 0) d ζ ∧
          (∀ a j, tail p a j = tail (flatBasis (frame u len q s t hη)) a j ∧
            tail p' a j = tail (flatBasis (frame u' len q s t hη)) a j) ∧
          (∀ a, (∀ v ∈ tail p a 0, F (crop _ V ((C^n) v)) = 0) ∧
            (∀ i, ∃ v ∈ tail p a 0, (C^H) v =
              includeOld _ V (includeOld U Z (includeOld Y _ (f ((a,true),i))))) ∧
            (∀ r i, ∃ v ∈ tail p a 0, (C^H) v = star u len q s t η a r i)) ∧
          ∀ x : Bool → Op X, Admissible b T I x →
          ∀ M : ℝ, 0 ≤ M → (∀ k, Good (x k) M) →
            let cost := ∑ j ∈ S, ‖P x j‖
            cost ≤ M * (δ/4/2) ∧
            Good ((∑ j ∈ S, P x j • C^j) -
              paired (paired (paired ((fromBasis b f T D ht hf).delta x) 0) 0) 0) (M*δ-cost) ∧
            Good ((∑ j ∈ S, P x j • C'^j) -
              paired (paired (paired ((fromBasis b f' T D' ht hf').delta x) 0) 0) 0) (M*δ-cost) := by
  intro b₀ I
  obtain ⟨K,hk,hD,hD'⟩ := bound_pair f f' D D'
  obtain ⟨r,hr₀,hr₁,low⟩ :=
    stability_with_banks (show 0 ≤ max K ‖ρ‖ from le_max_of_le_left hk) hz d
  have hp : 0 < r/4 := by positivity
  obtain ⟨R,hR,c,hc,bc,W,W',made,_,_,_,w,w',deg,lift⟩ :=
    triangular_lift b T hd ht f f' D D' hf hf' ρ hr B (δ := δ/4) (by positivity) hp
  refine ⟨R,hR,c,hc,bc,?_⟩
  intro L S P n H Z U V F
  have gl : Good L ‖ρ‖ := ref_tail_good _ _ _ _ _ hr.le
  have valid (j : ℕ) (hj : j ∈ S) : B < j ∧ j < n :=
    ⟨bc.trans_le (deg j hj).1,(deg j hj).2⟩
  have positive (j : ℕ) (hj : j ∈ S) : 0 < j ∧ j < n :=
    ⟨(Nat.zero_le _).trans_lt (valid j hj).1,(valid j hj).2⟩
  have hn : 1 < n := (show 1 < c by omega).trans_le (Nat.le_mul_of_pos_left _ hd)
  obtain ⟨len,A,A',u,u',_,_,fit,fit',chart,a,a',last,t,ht₀,_,next⟩ := geometry_made b made B q hp hr₁
  refine ⟨valid,gl,len,u,u',fit,fit',chart,last,t,ht₀,?_⟩
  intro s η hη G
  obtain ⟨C,C',p,p',e,e',f₁,f₂,v,v',k,k',tailEq,deep⟩ := next s η hη
  refine ⟨C,C',p,p',e,e',f₁,f₂,low U Z V (paired_good hD gl) w hn a v,
    low U Z V (paired_good hD' gl) w' hn a' v',tailEq,deep,?_⟩
  intro x hx M hm hu cost
  obtain ⟨co,old,old'⟩ := lift x hx M hm hu
  exact ⟨co,twice_budget k S (P x) positive _ he hm co old,
    twice_budget k' S (P x) positive _ he hm co old'⟩

#print axioms writing_layer
#check @writing_layer
end OrbitRows.Splice.Geo
