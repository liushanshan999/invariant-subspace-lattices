import OrbitPortsBasis
import OrbitTriJoint

set_option autoImplicit false
noncomputable section
namespace OrbitInsert
open OrbitRows OrbitRows.Build Module Finset JoinInterpolation JoinPrice
variable {J X Y : Type} {d : ℕ} [Fintype J] [DecidableEq J]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def frameCost (f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ)) (D : Op Y) :=
  ∑ i, price f i * mass (D (f i))

theorem frame_bounds (f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ))
    (D : Op Y) (ρ : ℂ) (hr : 1 < ‖ρ‖) {K : ℝ}
    (hk : max ‖ρ‖ (max (frameCost f D) (frameCost f (nodeOp f D))) ≤ K) (c : ℕ) :
    let L := refTail (J × Bool) d d c (fun j => d-j) ρ
    Good (paired D L) K ∧ Good (paired (nodeOp f D) (0 : Op (Extra (J × Bool) d c))) K := by
  obtain ⟨hρ,hD,hV⟩ := (show ‖ρ‖ ≤ K ∧ frameCost f D ≤ K ∧ frameCost f (nodeOp f D) ≤ K by
    simpa only [max_le_iff] using hk)
  have hz : Good (0 : Op (Extra (J × Bool) d c)) 0 := by simp [Good,Bound,columns]
  exact ⟨Bound.mono (paired_good (basis_budget f D) (ref_tail_good _ _ _ _ _ hr.le))
    (max_le hD hρ),Bound.mono (paired_good (basis_budget f (nodeOp f D)) hz)
    (max_le hV ((norm_nonneg _).trans hρ))⟩

/-- The actual two-ended triangle. The only operators in the input
are old shifts. In particular the two error estimates required by
`lift_all_frames` are conclusions of the construction. -/
theorem triangular_lift (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X)
    (hd : 0 < d) (ht : Extends b T)
    (f f' : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ)) (D D' : Op Y)
    (hf : Extends f D) (hf' : Extends f' D')
    (ρ : ℂ) (hr : 1 < ‖ρ‖) (N : ℕ) {δ σ : ℝ} (he : 0 < δ) (hs : 0 < σ) :
    let B := Fintype.card (J × Bool)
    let I := Ico B d
    ∃ R : ℝ, 2 < R ∧ ∃ c : ℕ, d+2 < c ∧ N < c ∧
    ∃ W W' : Op (Y ⊕ Extra (J × Bool) d c),
      let L := refTail (J × Bool) d d c (fun j => d-j) ρ
      let s := degrees I B c
      let A := (coeffMap nodes R c I).comp (readMap b hd)
      Made f f' nodes ρ R W W' ∧
      (∀ v, extend _ f f' (W v) = W' (extend _ f f' v)) ∧
      W^(d*c) = 0 ∧ W'^(d*c) = 0 ∧ Good (W - paired D L) σ ∧ Good (W' - paired D' L) σ ∧
      (∀ j ∈ s, c ≤ j ∧ j < d*c) ∧
      ∀ U : Bool → Op X, Admissible b T I U →
      ∀ M : ℝ, 0 ≤ M → (∀ k, Good (U k) M) →
        (∑ j ∈ s, ‖A U j‖) ≤ M*(δ/2) ∧
        Good ((∑ j ∈ s, A U j • W^j) - paired ((fromBasis b f T D ht hf).delta U) 0) (M*(δ/2)) ∧
        Good ((∑ j ∈ s, A U j • W'^j) - paired ((fromBasis b f' T D' ht hf').delta U) 0)
          (M*(δ/2)) := by
  intro B I
  let priceOf := fun (e : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ)) (H : Op Y) =>
    max ‖ρ‖ (max (frameCost e H) (frameCost e (nodeOp e H)))
  let K := max (priceOf f D) (priceOf f' D')
  have hk : 0 ≤ K := (norm_nonneg ρ).trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨R,hR,all⟩ := lift_all_frames b hd T ht hk he
  have pos : 0 < R := by linarith
  have eps : 0 < min σ (2/R) := lt_min hs (by positivity)
  have le : min σ (2/R) ≤ 1 := (min_le_right _ _).trans ((div_le_one pos).mpr hR.le)
  obtain ⟨c,hc,hn,W,W',made,e,⟨n,h,k⟩,n',h',k'⟩ := tri_joint f f' nodes hd D
    (nodeOp f D) D' (nodeOp f' D') hf hf' (node_eq f D) (node_eq f' D') ρ hr N pos eps le
  obtain ⟨deg,lift⟩ := all c (by omega)
  refine ⟨R,hR,c,hc,hn,W,W',made,e,n,n',Bound.mono h (min_le_left _ _),
    Bound.mono h' (min_le_left _ _),deg,?_⟩
  intro U hU M hm hu
  obtain ⟨coef,ok⟩ := lift U hU M hm hu
  let L := refTail (J × Bool) d d c (fun j => d-j) ρ
  have p := frame_bounds f D ρ hr (show priceOf f D ≤ K from le_max_left _ _) c
  have q := frame_bounds f' D' ρ hr (show priceOf f' D' ≤ K from le_max_right _ _) c
  have a := ok _ W _ _ ((fromBasis b f T D ht hf).pad L) p.1 p.2 (Bound.mono h (min_le_right _ _)) k
  have a' := ok _ W' _ _ ((fromBasis b f' T D' ht hf').pad L) q.1 q.2
    (Bound.mono h' (min_le_right _ _)) k'
  rw [Ports.pad_delta] at a a'
  exact ⟨coef,a,a'⟩

#print axioms frame_bounds
#print axioms triangular_lift
#check @triangular_lift
end OrbitInsert
