import OrbitCarryBand

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open Module Build OrbitField OrbitInsert Finset
variable {J J' X Y E : Type} [Fintype X] [Fintype Y] [PseudoMetricSpace E] {d D B B' : ℕ}

def ends (F : Bool → E → X → ℂ) (U : (X → ℂ) → Act X) (z : E) :
    Bool → Act X := fun k => U (F k z)

theorem ends_bound (F : Bool → E → X → ℂ) {L : ℝ} (hl : 0 ≤ L)
    (hf : ∀ k x y, ‖F k x - F k y‖ ≤ L * dist x y)
    {U : (X → ℂ) → Act X} {A : ℝ} (ha : 0 ≤ A) (hu : TinyVector U A) :
    (∀ x, ‖ends F U x‖ ≤ A) ∧
      ∀ x y, ‖ends F U x - ends F U y‖ ≤ A * L * dist x y := by
  refine ⟨fun x => (pi_norm_le_iff_of_nonneg ha).mpr fun k => hu.1 _,?_⟩
  intro x y
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  rw [mul_assoc]
  apply (hu.2 (F k x) (F k y)).trans
  rw [dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (hf k x y) ha

theorem clipped_map {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (Q : V →L[ℂ] W)
    {f : E → V} {A L : ℝ} (ha : 0 ≤ A) (hl : 0 ≤ L)
    (h₁ : ∀ x, ‖f x‖ ≤ A) (h₂ : ∀ x y, ‖f x - f y‖ ≤ L * dist x y)
    {ψ : E → ℝ} (hp : Regular ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ TinyVector (fun x => (ψ x : ℂ) • Q (f x)) M := by
  obtain ⟨K,hk,h,l⟩ := hp
  let M := K * (‖Q‖ * A)
  let N := K * (‖Q‖ * L)
  have hm : 0 ≤ M := by unfold M; positivity
  have hn : 0 ≤ N := by unfold N; positivity
  have a (x : E) : ‖Q (f x)‖ ≤ ‖Q‖ * A :=
    (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h₁ x) (norm_nonneg _))
  refine ⟨M+N,add_nonneg hm hn,?_,?_⟩
  · intro x
    rw [norm_smul,Complex.norm_real]
    exact (mul_le_mul (h x) (a x) (norm_nonneg _) hk).trans (le_add_of_nonneg_right hn)
  intro x y
  rw [show (ψ x : ℂ) • Q (f x) - (ψ y : ℂ) • Q (f y) =
      ((ψ x - ψ y : ℝ) : ℂ) • Q (f x) + (ψ y : ℂ) • Q (f x - f y) by
    rw [Complex.ofReal_sub,sub_smul,map_sub,smul_sub,sub_add_sub_cancel]]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,add_mul]
  apply add_le_add
  · exact (mul_le_mul (l x y) (a x) (norm_nonneg _) (by positivity)).trans
      (le_of_eq (by unfold M; ring))
  have b := (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h₂ x y) (norm_nonneg Q))
  exact (mul_le_mul (h y) b (norm_nonneg _) hk).trans (le_of_eq (by unfold N; ring))

def field (s : Finset ℕ) (P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)) (C : Op Y)
    (F : Bool → E → X → ℂ) (ψ : E → ℝ) (U : (X → ℂ) → Act X) (z : E) : Act Y :=
  (ψ z : ℂ) • eval s P C (ends F U z)

theorem carry_action (s : Finset ℕ) (P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)) (C : Op Y)
    (p : Basis (J' × Fin D) ℂ (Y → ℂ)) (hs : s ⊆ Ico B' D)
    (F : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ)) {ψ : (Y → ℂ) → ℝ} (hp : Regular ψ)
    {b : Basis (J × Fin d) ℂ (X → ℂ)} {T : Op X} {U : (X → ℂ) → Act X}
    (hu : Action b T B U) :
    Action p C B' (field s P C (fun k => F k) ψ U) := by
  obtain ⟨A,ha,h⟩ := hu.1
  let L := ∑ k, ‖(F k).toContinuousLinearMap‖
  have hl : 0 ≤ L := sum_nonneg fun _ _ => norm_nonneg _
  have hf (k) (x y : Y → ℂ) : ‖F k x - F k y‖ ≤ L * dist x y := by
    rw [← map_sub,dist_eq_norm]
    apply ((F k).toContinuousLinearMap.le_opNorm _).trans
    exact mul_le_mul_of_nonneg_right (single_le_sum
      (fun j _ => norm_nonneg (F j).toContinuousLinearMap) (mem_univ k)) (norm_nonneg _)
  obtain ⟨g,l⟩ := ends_bound (fun k => F k) hl hf ha h
  exact ⟨clipped_map (eval s P C).toContinuousLinearMap ha (mul_nonneg ha hl) g l hp,
    fun x => eval_window s P C p hs _ _⟩

#print axioms ends_bound
#print axioms clipped_map
#print axioms carry_action
#check @carry_action
end OrbitRows.Splice.Geo.Carry
