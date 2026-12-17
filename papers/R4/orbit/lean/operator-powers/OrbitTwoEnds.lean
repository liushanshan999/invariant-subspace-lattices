import OrbitRecover

set_option autoImplicit false
noncomputable section
namespace OrbitInsert
open OrbitRows OrbitRows.Build JoinPrice JoinInterpolation Module Finset
variable {J X Z : Type} {d : ℕ} [Fintype J] [DecidableEq J]

/-- The two slots need not be orthogonal in physical coordinates. -/
structure Ports (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X) (D V : Op Z) where
  put : Bool → (X → ℂ) →ₗ[ℂ] (Z → ℂ)
  get : Bool → (Z → ℂ) →ₗ[ℂ] (X → ℂ)
  step : ∀ k x, put k (T x) = D (put k x)
  weight : ∀ k a i, V (put k (b (a,i))) = nodes (a,k) • D (put k (b (a,i)))
  rest : ∀ x, V (x - (put false (get false x) + put true (get true x))) = 0

variable {b : Basis (J × Fin d) ℂ (X → ℂ)} {T : Op X} {D V : Op Z}

def Ports.delta (p : Ports b T D V) (U : Bool → Op X) : Op Z :=
  ((p.put false).comp (U false)).comp (p.get false) +
  ((p.put true).comp (U true)).comp (p.get true)

theorem exact_delta (p : Ports b T D V) (hd : 0 < d) (ht : Extends b T)
    (U : Bool → Op X) (hU : Admissible b T (Ico (Fintype.card (J × Bool)) d) U) :
    model nodes (readMap b hd U) (Ico (Fintype.card (J × Bool)) d) D V = p.delta U := by
  apply LinearMap.ext
  intro x
  have h := on_kernel nodes (readMap b hd U) (Ico (Fintype.card (J × Bool)) d) D V _ (p.rest x)
  rw [map_sub,map_add,sub_eq_zero,
    recover_end b hd T ht U hU D V false _ (p.step false) (p.weight false),
    recover_end b hd T ht U hU D V true _ (p.step true) (p.weight true)] at h
  exact h

variable [Fintype X] [DecidableEq X]

/-- One polynomial for *all* ambient frames with the same old slots.
The size of the new space and the targets are chosen after R. -/
theorem lift_all_frames (b : Basis (J × Fin d) ℂ (X → ℂ)) (hd : 0 < d)
    (T : Op X) (ht : Extends b T) {K δ : ℝ} (hk : 0 ≤ K) (he : 0 < δ) :
    let B := Fintype.card (J × Bool)
    let I := Ico B d
    ∃ R : ℝ, 2 < R ∧ ∀ P : ℕ, 0 < P →
    let s := degrees I B P
    let L := (coeffMap nodes R P I).comp (readMap b hd)
    (∀ j ∈ s, P ≤ j ∧ j < d*P) ∧
    ∀ (U : Bool → Op X), Admissible b T I U →
    ∀ M : ℝ, 0 ≤ M → (∀ k, Good (U k) M) →
      (∑ j ∈ s, ‖L U j‖) ≤ M * (δ/2) ∧
      ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (W D V : Op Y) (p : Ports b T D V),
        Good D K → Good V K → Good (W-D) (2/R) →
        Good ((R : ℂ)⁻¹ • W^P - V) (2/R) →
        Good ((∑ j ∈ s, L U j • W^j) - p.delta U) (M * (δ/2)) := by
  intro B I
  obtain ⟨R,hr,H⟩ := uniform_ends b hd hk he
  refine ⟨R,hr,?_⟩
  intro P hp s L
  refine ⟨(H P hp).1,?_⟩
  intro U hu M hm hM
  obtain ⟨hc,hw⟩ := (H P hp).2 U M hm hM
  refine ⟨hc,?_⟩
  intro Y _ _ W D V p hD hV hW hY
  rw [← exact_delta p hd ht U hu]
  exact hw Y W D V hD hV hW hY

#print axioms exact_delta
#print axioms lift_all_frames
#check @lift_all_frames
end OrbitInsert
