import OrbitMatrixActionSpace

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open Filter Topology Finset
open scoped ENNReal

theorem vector_sum (p : Scale) (x : Space p) :
    HasSum (fun i => coord p i x • vec p i) x := by
  by_cases hp : p.val = ∞
  · have eq : p = supScale := Subtype.ext hp
    subst p
    rw [HasSum,Metric.tendsto_nhds]
    intro ε he
    have hx : Tendsto (fun n => coord supScale n x) atTop (𝓝 0) := x.property
    obtain ⟨k,hk⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hx _ (half_pos he))
    filter_upwards [eventually_ge_atTop (range k)] with s hs
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self he)
    let y := ∑ i ∈ s, coord supScale i x • vec supScale i
    apply lp.norm_le_of_forall_le (f := (y-x).val) (half_pos he).le
    intro n
    change ‖coord supScale n (y-x)‖ ≤ _
    rw [map_sub]
    by_cases hn : n ∈ s
    · simpa [y,map_sum,coord_vec,hn] using (half_pos he).le
    have hnk : k ≤ n := le_of_not_gt (fun h => hn (hs (mem_range.mpr h)))
    simpa [y,map_sum,coord_vec,hn] using (hk n hnk).le
  rw [HasSum,tendsto_subtype_rng]
  have e (i : ℕ) : (coord p i x • vec p i).val =
      lp.single (E := fun _ : ℕ => ℂ) p.val i (x.val i) := by
    change x.val i • lp.single (E := fun _ : ℕ => ℂ) p.val i 1 = _
    rw [← lp.single_smul,smul_eq_mul,mul_one]
  simp only [Submodule.coe_sum,e]
  exact lp.hasSum_single hp x.val

theorem matrix_action {B : ℕ → ℕ → ℂ} {T : ∀ p, Space p →L[ℂ] Space p}
    (entries : ∀ p r c, coord p r (T p (vec p c)) = B r c)
    (p : Scale) (x : Space p) (r : ℕ) :
    HasSum (fun c => B r c * coord p c x) (coord p r (T p x)) := by
  have z := ((coord p r).comp (T p)).hasSum (vector_sum p x)
  simpa only [ContinuousLinearMap.comp_apply,map_smul,entries,smul_eq_mul,mul_comm] using z

#print axioms vector_sum
#print axioms matrix_action
end OrbitSeq
