import OrbitCarryWeight

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open Module OrbitField

variable {J I X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {d c B m : ℕ}

/-- A common action, with a uniform bound for every allowed multiplier.
The target vector is constant on the nonzero set of each multiplier. -/
theorem multiply_delivery {b : Basis (J × Fin d) ℂ (X → ℂ)} {T : Op X}
    {U : (X → ℂ) → Act X} {w : (X → ℂ) → X → ℂ} {A ε K : ℝ}
    (ha : 0 ≤ A) (he : 0 ≤ ε) (hk : 0 ≤ K)
    (hu : TinyVector U A) (win : ∀ z, Window b T B (U z))
    (err : TinyVector (fun z => w z - U z z) ε)
    {f : (X → ℂ) → ℝ} (hf : Tiny f K) (y : X → ℂ) (on : ∀ z, f z ≠ 0 → w z = y) :
    Action b T B (weight f U) ∧ TinyVector (weight f U) (2*K*A) ∧
      (∀ z, f z = 0 → weight f U z = 0) ∧
      TinyVector (fun z => (f z : ℂ) • y - weight f U z z) (2*K*ε) := by
  refine ⟨weight_action ⟨K,hk,hf⟩ ⟨⟨A,ha,hu⟩,win⟩,tiny_weight hk ha hf hu,
    fun z h => by apply ContinuousLinearMap.ext; intro x; simp [weight,h],?_⟩
  have eq : (fun z => (f z : ℂ) • y - weight f U z z) =
      weight f (fun z => w z - U z z) := by
    funext z
    by_cases h : f z = 0
    · simp [weight,h]
    simp only [weight,ContinuousLinearMap.smul_apply,smul_sub,on z h]
  rw [eq]
  exact tiny_weight hk he hf err

variable (b : Basis (J × Fin d) ℂ (X → ℂ)) (P : Finset J → Prop)
    (f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ))
    (a : J) (v : X → ℂ)

def Supported (F : (Z → ℂ) →ₗ[ℂ] (X → ℂ))
    (R L t K : ℝ) (φ : (Z → ℂ) → ℝ) : Prop :=
  Tiny φ K ∧ ∃ g : (X → ℂ) → ℝ,
    (∀ x y, ‖g x - g y‖ ≤ L * dist x y) ∧
    (∀ I, P I → a ∉ I → ∀ x ∈ colours b I 0, g x = 0) ∧
    ∀ z, φ z ≠ 0 → ‖z‖ ≤ R ∧ t ≤ g (F z)

/-- The target and its tolerance are fixed before the new operator is
selected. The multiplier and even its readout may be chosen afterwards. -/
theorem shared_delivery [Fintype J] (hp : P ∅) (hv : v ∈ tail b a 0)
    (c B m : ℕ) {R L t K ε : ℝ} (hr : 0 < R) (hl : 0 < L) (ht : 0 < t)
    (hk : 0 ≤ K) (he : 0 < ε) :
    let S := Place J Y d c B m
    let F := front b f c B m
    let y := includeOld _ (Slots J m (d*c+2)) (putEnd b f c B true v)
    ∃ w : Target b P F, ∀ (T : Op S)
      (p : Basis (J × Fin (sizeOfStep d c B m)) ℂ (S → ℂ)), delivered b P f T p w →
      ∃ U : (S → ℂ) → Act S, ∃ M : ℝ, 0 ≤ M ∧
        ∀ φ, Supported b P a F R L t K φ →
          Action p T B (weight φ U) ∧ TinyVector (weight φ U) M ∧
          (∀ z, φ z = 0 → weight φ U z = 0) ∧
          TinyVector (fun z => (φ z : ℂ) • y - weight φ U z z) ε := by
  intro S F y
  obtain ⟨δ,hδ,pay⟩ := choose (2*K) he
  obtain ⟨w,hw,_,on⟩ := universal_target b P hp F a v hv hr hl ht hδ
  refine ⟨w,?_⟩
  intro T p h
  obtain ⟨U,⟨⟨A,ha,hu⟩,win⟩,_,err⟩ := h
  rw [hw] at err
  refine ⟨U,2*K*A,by positivity,?_⟩
  rintro φ ⟨hφ,g,lip,off,supp⟩
  have h := multiply_delivery ha hδ.le hk hu win err hφ y (by
    intro z hz
    rw [on g lip off z (supp z hz).1 (supp z hz).2])
  have le := pay δ hδ.le le_rfl
  exact ⟨h.1,h.2.1,h.2.2.1,fun x => (h.2.2.2.1 x).trans le,
    fun x z => (h.2.2.2.2 x z).trans (mul_le_mul_of_nonneg_right le dist_nonneg)⟩

#print axioms multiply_delivery
#print axioms shared_delivery
#check @shared_delivery
end OrbitRows.Splice.Geo.Carry
