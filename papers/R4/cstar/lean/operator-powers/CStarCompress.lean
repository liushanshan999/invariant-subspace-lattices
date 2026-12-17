import CStarStrict
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

set_option autoImplicit false
noncomputable section
namespace Recut
open Filter Topology
open scoped CStarAlgebra
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

def kernel (π : A →⋆ₐ[ℂ] B) : NonUnitalStarSubalgebra ℂ A where
  carrier := {a | π a = 0}
  add_mem' := fun ha hb => (map_add π _ _).trans (by rw [ha,hb,add_zero])
  zero_mem' := map_zero π
  mul_mem' := fun ha _ => (map_mul π _ _).trans (by rw [ha,zero_mul])
  smul_mem' := fun r _ ha => (map_smul π r _).trans (by rw [ha,smul_zero])
  star_mem' := fun ha => (map_star π _).trans (by rw [ha,star_zero])

theorem compress [Nontrivial A] (π : A →⋆ₐ[ℂ] B) (x d : A) :
    ∃ l : Filter A, l.NeBot ∧ StrictLeft π l id x ∧
      StrictLeft π l star (star x) ∧
      ∀ᶠ y in l, π y = π x + π d ∧ dist y x ≤ 4*‖d‖ := by
  have hπ : LipschitzWith 1 π := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm,map_sub] using
      NonUnitalStarAlgHom.norm_apply_le π (a-b)
  let J := kernel π
  haveI : IsClosed (J : Set A) := isClosed_eq hπ.continuous continuous_const
  letI : PartialOrder J := CStarAlgebra.spectralOrder J
  letI : StarOrderedRing J := CStarAlgebra.spectralOrderedRing J
  let l := CStarAlgebra.approximateUnit J
  have hl := CStarAlgebra.increasingApproximateUnit J
  haveI : l.NeBot := hl.neBot
  let u := fun e : J => (1:A) - e.val
  have ub : ∀ᶠ e in l, ‖u e‖ ≤ 2 := by
    filter_upwards [hl.eventually_norm] with e he
    have hn : ‖e.val‖ ≤ 1 := he
    exact (norm_sub_le _ _).trans ((add_le_add (norm_one (α := A)).le hn).trans (by norm_num))
  have us : ∀ᶠ e in l, star (u e) = u e := by
    filter_upwards [hl.eventually_star_eq] with e he
    unfold u
    rw [star_sub,star_one,show star (e.val) = e.val from congrArg Subtype.val he]
  have decay (j : A) (hj : π j = 0) (z : A) :
      Tendsto (fun e => j * (u e * z * u e)) l (𝓝 0) := by
    let a : J := ⟨j,hj⟩
    have h : Tendsto (fun e : J => j * e.val) l (𝓝 j) :=
      (continuous_subtype_val.tendsto a).comp (hl.tendsto_mul_left a)
    have h0 : Tendsto (fun e => j * u e) l (𝓝 0) := by
      simpa only [u,mul_sub,mul_one,sub_self] using
        (tendsto_const_nhds (x := j)).sub h
    have h1 := h0.mul_const z
    rw [zero_mul] at h1
    simpa only [mul_assoc] using (show Tendsto (fun e => j * u e * z * u e) l (𝓝 0) from
      h1.zero_mul_isBoundedUnder_le (g := u) ⟨2,ub⟩)
  let f := fun e => x + u e * d * u e
  refine ⟨l.map f, inferInstance,?_,?_,?_⟩
  · intro j hj
    rw [tendsto_map'_iff]
    simpa only [Function.comp_def,f,id_eq,add_sub_cancel_left] using decay j hj d
  · intro j hj
    rw [tendsto_map'_iff]
    apply (decay j hj (star d)).congr'
    filter_upwards [us] with e he
    simp only [Function.comp_apply,f,star_add,star_mul,he,add_sub_cancel_left,mul_assoc]
  · rw [eventually_map]
    filter_upwards [ub] with e he
    have hz : π e.val = 0 := e.property
    have eq : π (u e) = 1 := by simp [u,hz]
    refine ⟨by simp [f,eq],?_⟩
    rw [dist_eq_norm,show f e - x = u e * d * u e from add_sub_cancel_left _ _]
    apply (norm_mul_le _ _).trans
    have h := (norm_mul_le (u e) d).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
    exact (mul_le_mul h he (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

#print axioms compress
end Recut
