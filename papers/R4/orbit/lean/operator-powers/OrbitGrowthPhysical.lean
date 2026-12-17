import OrbitGrowthDock

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Growth
open Module Build OrbitInsert Finset JoinPrice
variable {J K X : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype X] [DecidableEq X] {d m : ℕ}

local instance dockEq (d c B : ℕ) : DecidableEq (Dock J (X ⊕ X) d c B) :=
  letI : DecidableEq (StageIndex J (X ⊕ X) d c) := inferInstance
  letI : DecidableEq (Bank J (d*c) B) := inferInstance
  inferInstance

local instance stepEq (d c B : ℕ) :
    DecidableEq (Dock J (X ⊕ X) d c B ⊕ K × Fin (Length (d*c) B)) :=
  letI : DecidableEq (Dock J (X ⊕ X) d c B) := dockEq d c B
  letI : DecidableEq (K × Fin (Length (d*c) B)) := inferInstance
  inferInstance

local instance spaceEq (d c B m : ℕ) : DecidableEq (Space J K X d c B m) :=
  letI : DecidableEq (Dock J (X ⊕ X) d c B ⊕ K × Fin (Length (d*c) B)) := stepEq d c B
  letI : DecidableEq (Slots (J ⊕ K) m (Length (d*c) B)) := inferInstance
  inferInstance

/-- The physical ordinary step before the terminal affine rectangle.
The old frame, a finite set of additional colours, and the desired relation
rules determine a single pair of stages for all admissible endpoint pairs. -/
theorem ordinary (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X)
    (hd : 0 < d) (ht : Extends b T)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)
    (ρ : ℂ) (hr : 1 < ‖ρ‖) (B : ℕ) (q : Fin m → Rule (J ⊕ K))
    {δ ζ β ε : ℝ} (he : 0 < δ) (hz : 0 < ζ) (hb : 0 < β) (hw : 0 < ε) :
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
    let U := Space J K X d c B m
    let H : Op U := paired (paired (paired (paired (physicalChange G ha).toLinearMap
      LinearMap.id) LinearMap.id) LinearMap.id) LinearMap.id
    (∀ j ∈ S, B < j ∧ j < d*c) ∧ Good L ‖ρ‖ ∧
    ∃ C C' : Op U, ∃ w w' : Basis ((J ⊕ K) × Fin (depth d c B m)) ℂ (U → ℂ),
      Extends w C ∧ Extends w' C' ∧
      (∀ i, H (w i) = w' i) ∧ (∀ x, H (C x) = C' (H x)) ∧
      Stable C (paired (paired (paired (paired D L) 0) 0) 0) d ζ ∧
      Stable C' (paired (paired (paired (paired D' L) 0) 0) 0) d ζ ∧
      Relations b (both b f c B) (readEnd b f c B) G.toLinearMap q w β ε ∧
      ∀ x : Bool → Op X, Admissible b T I x →
      ∀ M : ℝ, 0 ≤ M → (∀ k, Good (x k) M) →
        (∑ j ∈ S, ‖P x j‖) ≤ M*(δ/16/2) ∧
        Good ((∑ j ∈ S, P x j • C^j) -
          paired (paired (paired (paired ((fromBasis b f T D ht
            (physical_extends b G ha ht)).delta x) 0) 0) 0) 0) (M*δ/4) ∧
        Good ((∑ j ∈ S, P x j • C'^j) -
          paired (paired (paired (paired ((fromBasis b f' T D' ht
            (auxiliary_extends b G ha ht)).delta x) 0) 0) 0) 0) (M*δ/4) := by
  intro f f' D D' b₀ I
  obtain ⟨Q,hQ,hD,hD'⟩ := bound_pair f f' D D'
  have hk : 0 ≤ max Q ‖ρ‖ := le_max_of_le_left hQ
  obtain ⟨r,hr₀,hr₁,small⟩ := low_polynomials d hk (lt_min hz (by norm_num : (0:ℝ) < 1))
  have hp : 0 < r/4 := by positivity
  have le : r/4 ≤ 1 := by linarith [(lt_min_iff.mp hr₁).2]
  obtain ⟨R,hR,c,hc,bc,W,W',made,_,_,_,v,v',deg,lift⟩ := triangular_lift b T hd ht
    f f' D D' (physical_extends b G ha ht) (auxiliary_extends b G ha ht)
    ρ hr B (δ := δ/16) (by positivity) hp
  refine ⟨R,hR,c,hc,bc,?_⟩
  intro L S P U H
  have gl : Good L ‖ρ‖ := ref_tail_good _ _ _ _ _ hr.le
  have hn : 1 < d*c := (show 1 < c by omega).trans_le (Nat.le_mul_of_pos_left _ hd)
  have valid (j : ℕ) (hj : j ∈ S) : B < j ∧ j < d*c :=
    ⟨bc.trans_le (deg j hj).1,(deg j hj).2⟩
  have pos (j : ℕ) (hj : j ∈ S) : 0 < j ∧ j < d*c :=
    ⟨(Nat.zero_le _).trans_lt (valid j hj).1,(valid j hj).2⟩
  obtain ⟨A,A',u,u',e,e',fit,_,chart,_,p,p',tr,tr',_⟩ := link_made b made B hp le
  obtain ⟨Z,Z',C,C',w,w',h,h',cg,conj,z,z',y,y',rel⟩ := geometry b (both b f c B)
    (readEnd b f c B) G.toLinearMap q u u' e e' (fits b f fit) _
    (chart _ (physical_change_basis b G ha)) (d*c) hp hb hw
  refine ⟨valid,gl,C,C',w,w',h,h',cg,conj,?_,?_,rel,?_⟩
  · obtain ⟨base,err⟩ := low hr₀ hk (paired_good hD gl) v hn p z y
    apply stable_of_range
    intro a
    exact Bound.mono (small _ _ _ base err a)
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sum_nonneg fun _ _ => norm_nonneg _))
  · obtain ⟨base,err⟩ := low hr₀ hk (paired_good hD' gl) v' hn p' z' y'
    apply stable_of_range
    intro a
    exact Bound.mono (small _ _ _ base err a)
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sum_nonneg fun _ _ => norm_nonneg _))
  intro x hx M hm hu
  obtain ⟨co,old,old'⟩ := lift x hx M hm hu
  exact ⟨co,budget le tr z y S (P x) pos he hm co old,
    budget le tr' z' y' S (P x) pos he hm co old'⟩

#print axioms ordinary
#check @ordinary
end OrbitRows.Splice.Geo.Growth
