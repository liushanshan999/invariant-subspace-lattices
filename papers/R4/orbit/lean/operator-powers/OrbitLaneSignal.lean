import OrbitLaneTasks
import Mathlib.Topology.MetricSpace.HausdorffDistance

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module OrbitField Metric
variable {J X Z E : Type} [PseudoMetricSpace E] [Fintype X] [Fintype Z] {d : ℕ}

theorem cutoff_field {R : ℝ} (hr : 0 < R) {f : E → ℝ} {L : NNReal}
    (h : LipschitzWith L f) : Regular (fun x => cut R (f x)) := by
  refine ⟨1+L/R,by positivity,?_,?_⟩
  · intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (cut_range _ _).1]
    exact (cut_range _ _).2.trans (le_add_of_nonneg_right (by positivity))
  intro x y
  rw [Real.norm_eq_abs]
  have h1 := h.dist_le_mul x y
  rw [dist_eq_norm] at h1
  apply (cut_lip hr _ _).trans
  apply (div_le_div_of_nonneg_right h1 hr.le).trans
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  exact le_add_of_nonneg_left dist_nonneg

def signal (R t : ℝ) (g : (Z → ℂ) → ℝ) (v : X → ℂ) (x : Z → ℂ) :=
  (cut R ‖x‖ * (1-cut t (g x))) • v

theorem signal_target (b : Basis (J × Fin d) ℂ (X → ℂ)) (P : Finset J → Prop)
    (F : (Z → ℂ) →ₗ[ℂ] (X → ℂ)) (a : J) (v : X → ℂ) (hv : v ∈ tail b a 0)
    {R t ε : ℝ} (hr : 0 < R) (ht : 0 < t) (he : 0 < ε)
    (g : (Z → ℂ) → ℝ) {L : NNReal} (hg : LipschitzWith L g)
    (zero : ∀ x I, P I → a ∉ I → F x ∈ colours b I 0 → g x = 0) :
    ∃ w : Target b P F, w.ε = ε ∧ w.colour = a ∧ w.v = signal R t g v ∧
      ∀ x, ‖x‖ ≤ R → 2*t ≤ g x → w.v x = v := by
  let K := closedBall (0 : Z → ℂ) (2*R) ∩ {x | t ≤ ‖g x‖}
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const hg.continuous.norm)
  have reg : BoundedField (signal R t g v) := by
    have c : BoundedField (fun _ : Z → ℂ => v) :=
      ⟨‖v‖,norm_nonneg _,fun _ => le_rfl,fun x y => by rw [sub_self,norm_zero]; positivity⟩
    exact weighted_field c ((cutoff_field hr lipschitzWith_one_norm).mul
      ((OrbitField.const (E := Z → ℂ) (1:ℝ)).sub (cutoff_field ht hg)))
  have col (x : Z → ℂ) : signal R t g v x ∈ tail b a 0 := by
    rw [signal,← Complex.coe_smul]
    exact Submodule.smul_mem _ _ hv
  have supp (x : Z → ℂ) (h : signal R t g v x ≠ 0) : x ∈ K := by
    constructor
    · rw [mem_closedBall,dist_zero_right]
      by_contra! no
      exact h (by rw [signal,cut_out hr (by simpa using no.le : 2*R ≤ ‖‖x‖‖),zero_mul,zero_smul])
    change t ≤ ‖g x‖
    by_contra! no
    exact h (by rw [signal,cut_in ht no.le,sub_self,mul_zero,zero_smul])
  have avoid (x : Z → ℂ) (hx : x ∈ K) (I : Finset J) (hi : P I) (ha : a ∉ I)
      (mem : F x ∈ colours b I 0) : False := by
    have h : t ≤ ‖g x‖ := hx.2
    rw [zero x I hi ha mem,norm_zero] at h
    exact ht.not_ge h
  refine ⟨⟨a,_,reg,col,K,hc,supp,avoid,ε,he⟩,rfl,rfl,rfl,?_⟩
  intro x hx h
  change signal R t g v x = v
  rw [signal,cut_in hr (by simpa using hx : ‖‖x‖‖ ≤ R),
    cut_out ht (h.trans (le_abs_self _)),sub_zero,one_mul,one_smul]

#print axioms cutoff_field
#print axioms signal_target
end OrbitRows.Splice.Geo
