import OrbitCarryPhysical
import OrbitLaneDistance

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open Module OrbitField Finset Metric
variable {E V : Type} [PseudoMetricSpace E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    {K A : ℝ}

def weight (f : E → ℝ) (u : E → V) (x : E) := (f x : ℂ) • u x

theorem tiny_weight {f : E → ℝ} {u : E → V} (hk : 0 ≤ K) (ha : 0 ≤ A)
    (hf : Tiny f K) (hu : TinyVector u A) :
    TinyVector (weight f u) (2*K*A) := by
  constructor
  · intro x
    rw [weight,norm_smul,Complex.norm_real]
    exact (mul_le_mul (hf.1 x) (hu.1 x) (norm_nonneg _) hk).trans (by nlinarith)
  intro x y
  rw [show weight f u x - weight f u y =
      ((f x - f y : ℝ) : ℂ) • u x + (f y : ℂ) • (u x - u y) by
    rw [weight,weight,Complex.ofReal_sub,sub_smul,smul_sub,sub_add_sub_cancel]]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real]
  exact (add_le_add (mul_le_mul (hf.2 x y) (hu.1 x) (norm_nonneg _) (by positivity))
    (mul_le_mul (hf.1 y) (hu.2 x y) (norm_nonneg _) hk)).trans (le_of_eq (by ring))

variable {J X Z : Type} [Fintype X] [Fintype Z] {d B : ℕ}
    {b : Basis (J × Fin d) ℂ (X → ℂ)} {T : Op X}

theorem weight_window {U : Act X} (h : Window b T B U) (t : ℝ) :
    Window b T B ((t : ℂ) • U) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨fun j i => (t : ℂ) * a j i,?_⟩
  intro j i
  rw [ContinuousLinearMap.smul_apply,ha,← LinearMap.smul_apply,smul_sum]
  simp only [smul_smul]

theorem weight_action {f : E → ℝ} {u : E → Act X} (hf : Regular f)
    (hu : Action b T B u) : Action b T B (weight f u) := by
  obtain ⟨K,hk,h⟩ := hf
  obtain ⟨A,ha,v⟩ := hu.1
  exact ⟨⟨_,by positivity,tiny_weight hk ha h v⟩,fun x => weight_window (hu.2 x) _⟩

/-- A single target suffices for all readouts, even an infinite family.
The lower threshold and the common Lipschitz constant are measured in
the old coordinates. No regularity in the family parameter is needed. -/
theorem universal_target (b : Basis (J × Fin d) ℂ (X → ℂ)) (P : Finset J → Prop)
    (hp : P ∅) (F : (Z → ℂ) →ₗ[ℂ] (X → ℂ))
    (a : J) (v : X → ℂ) (hv : v ∈ tail b a 0)
    {R L t ε : ℝ} (hr : 0 < R) (hl : 0 < L) (ht : 0 < t) (he : 0 < ε) :
    ∃ w : Target b P F, w.ε = ε ∧ w.colour = a ∧
      ∀ g : (X → ℂ) → ℝ, (∀ x y, ‖g x - g y‖ ≤ L * dist x y) →
        (∀ I, P I → a ∉ I → ∀ x ∈ colours b I 0, g x = 0) →
        ∀ z, ‖z‖ ≤ R → t ≤ g (F z) → w.v z = v := by
  have ne : (missed b P a).Nonempty :=
    ⟨0,Set.mem_iUnion₂.mpr ⟨∅,⟨hp,notMem_empty a⟩,Submodule.zero_mem _⟩⟩
  let gap := fun z => infDist (F z) (missed b P a)
  have zero (z) (I) (hi : P I) (ha : a ∉ I) (h : F z ∈ colours b I 0) : gap z = 0 :=
    infDist_zero_of_mem (Set.mem_iUnion₂.mpr ⟨I,⟨hi,ha⟩,h⟩)
  obtain ⟨w,cost,col,_,on⟩ := signal_target b P F a v hv hr
    (half_pos (div_pos ht hl)) he gap
    ((lipschitz_infDist_pt _).comp F.toContinuousLinearMap.lipschitz) zero
  refine ⟨w,cost,col,?_⟩
  intro g lip off z hz high
  apply on z hz
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  apply (le_infDist ne).mpr
  intro y hy
  obtain ⟨I,hI,mem⟩ := Set.mem_iUnion₂.mp hy
  have diff := lip (F z) y
  rw [off I hI.1 hI.2 y mem,sub_zero,Real.norm_eq_abs] at diff
  rw [div_le_iff₀ hl,mul_comm]
  exact high.trans ((le_abs_self _).trans diff)

#print axioms tiny_weight
#print axioms weight_window
#print axioms weight_action
#print axioms universal_target
#check @universal_target
end OrbitRows.Splice.Geo.Carry
