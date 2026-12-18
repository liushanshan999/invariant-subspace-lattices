import OrbitGaugeBox

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open OrbitSeq OrbitField Module Finset
variable {J K X Y : Type} [Fintype X] [Fintype Y] {d e B B' : ℕ}
    {b : Basis (J × Fin d) ℂ (X → ℂ)} {T : Op X}
    {t : Basis (K × Fin e) ℂ (Y → ℂ)}
    {A R L C M r δ ε : ℝ} {U : (X → ℂ) → Act X}
    {s : Finset ℕ} {P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)}
    {W W' : Op Y} {D D' : (Bool → Op X) → Op Y}
    {H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)} {G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)}
    {F : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ)}

def nextCost (s : Finset ℕ) (P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)) (W : Op Y)
    (A L r : ℝ) := 2 * radialCost Y r * (‖(eval s P W).toContinuousLinearMap‖ * (A + A*L))

theorem nextCost_nonneg (s : Finset ℕ) (P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)) (W : Op Y)
    (ha : 0 ≤ A) (hl : 0 ≤ L) (hr : 0 < r) : 0 ≤ nextCost s P W A L r := by
  unfold nextCost radialCost
  positivity

theorem Box.extend (hu : Box b T B U A R) (ha : 0 ≤ A)
    (t : Basis (K × Fin e) ℂ (Y → ℂ)) (hs : s ⊆ Ico B' e)
    (P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)) (W : Op Y)
    (hf : Readers F L) (p : Scale) (hr : 0 < r) :
    Box t W B' (field s P W (fun k => F k) (radial p r) U)
      (nextCost s P W A L r) (2*r) := by
  let Q := (eval s P W).toContinuousLinearMap
  let E := ends (fun k => F k) U
  have hl := hf.1
  obtain ⟨v,l⟩ := ends_bound (fun k => F k) hl (fun k x y => by
    rw [← map_sub,dist_eq_norm]; exact hf.2 k _) ha hu.tiny
  have bound : TinyVector (fun z => Q (E z)) (‖Q‖ * (A+A*L)) := by
    constructor
    · intro z
      exact (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((v z).trans (le_add_of_nonneg_right (by positivity))) (norm_nonneg _))
    intro x y
    rw [← map_sub,mul_assoc]
    apply (Q.le_opNorm _).trans
    exact mul_le_mul_of_nonneg_left ((l x y).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) dist_nonneg)) (norm_nonneg _)
  refine ⟨tiny_weight (by unfold radialCost; positivity) (by positivity)
    (radial_tiny p hr) bound,fun _ => eval_window s P W t hs _ _,?_⟩
  intro z hz
  refine (sup_le_size p z).trans (radial_support p hr _ (fun eq => hz ?_))
  rw [field,eq,Complex.ofReal_zero]
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.zero_apply,zero_smul]

variable [DecidableEq X] [DecidableEq Y]

/-- Each continuation, even long after the active part of its batch,
increases the auxiliary coefficient budget only by the fee of this step. -/
theorem Lift.extend (h : Lift b T B s P W W' D D' δ)
    (t : Basis (K × Fin e) ℂ (Y → ℂ)) (hs : s ⊆ Ico B' e)
    (hc : Chart H C) (hf : Readers F L) (comm : ∀ x, H (W x) = W' (H x))
    (copy : Copies G H.toLinearMap D D') (hr : 0 < r) (ha : 0 ≤ A)
    (pay : Fees X A L C r δ ε) (p : Scale) (hu : Box b T B U A R) :
    let V := field s P W (fun k => F k) (radial p r) U
    Box t W B' V (nextCost s P W A L r) (2*r) ∧
    Residual p r H V (copyValue F D U) ε ∧
    ∀ M, 0 ≤ M → Aux G U M → Aux H V (M + ε) := by
  intro V
  refine ⟨hu.extend ha t hs P W hf p hr,
    h.both hc hf comm copy.chart hr ha hu.tiny hu.band pay p,?_⟩
  intro M hm hm' z
  have g := h.auxiliary_bound H copy comm ha hm (ends (fun k => F k) U z)
    (fun _ => hu.band _) (fun _ => hu.tiny.1 _) (fun _ => hm' _) (radial_norm p r z)
  exact Bound.mono g (add_le_add le_rfl pay.coeff)

#print axioms nextCost_nonneg
#print axioms Box.extend
#print axioms Lift.extend
#check @Lift.extend
end OrbitRows.Splice.Geo.Carry
