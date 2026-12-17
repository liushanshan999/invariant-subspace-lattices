import OrbitSeqCut

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open Finset Filter Topology
open scoped ENNReal
variable (p : Scale)

theorem cut_sum {X : Type} [Fintype X] (i : X ↪ ℕ) (x : Space p) :
    (cut p i x).val = ∑ n ∈ univ.map i,
      lp.single (E := fun _ : ℕ => ℂ) p.val n (x.val n) := by
  apply lp.ext
  funext n
  rw [lp.coeFn_sum]
  simp only [lp.coeFn_single,Finset.sum_apply,Finset.sum_pi_single]
  by_cases h : n ∈ univ.map i
  · rw [if_pos h]
    obtain ⟨k,_,hk⟩ := mem_map.mp h
    exact cut_on p i x ⟨k,hk⟩
  rw [if_neg h]
  apply cut_off p i x
  rintro ⟨k,hk⟩
  exact h (mem_map.mpr ⟨k,mem_univ _,hk⟩)

variable {X : ℕ → Type} [∀ m, Fintype (X m)] (i : ∀ m, X m ↪ ℕ)

def Exhausts : Prop := ∀ n, ∀ᶠ m in atTop, n ∈ Set.range (i m)

theorem windows (h : Exhausts i) :
    Tendsto (fun m => univ.map (i m)) atTop atTop := by
  apply tendsto_atTop.2
  intro s
  change ∀ᶠ m in atTop, ∀ n ∈ s, n ∈ univ.map (i m)
  rw [eventually_all_finset]
  intro n _
  filter_upwards [h n] with m hm
  obtain ⟨k,hk⟩ := hm
  exact mem_map.mpr ⟨k,mem_univ _,hk⟩

theorem exhaust (h : Exhausts i) (x : Space p) :
    Tendsto (fun m => cut p (i m) x) atTop (𝓝 x) := by
  by_cases hp : p.val = ∞
  · have eq : p = supScale := Subtype.ext hp
    subst p
    rw [Metric.tendsto_nhds]
    intro ε he
    have hx : Tendsto (fun n => coord supScale n x) atTop (𝓝 0) := x.property
    obtain ⟨k,hk⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hx _ (half_pos he))
    filter_upwards [(windows i h).eventually (eventually_ge_atTop (range k))] with m hm
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self he)
    apply lp.norm_le_of_forall_le (f := (cut supScale (i m) x - x).val) (half_pos he).le
    intro n
    change ‖coord supScale n (cut supScale (i m) x - x)‖ ≤ _
    rw [map_sub]
    by_cases hn : n ∈ Set.range (i m)
    · rw [cut_on _ _ _ hn,sub_self,norm_zero]
      exact (half_pos he).le
    have hnk : k ≤ n := by
      by_contra! no
      obtain ⟨a,_,eq⟩ := mem_map.mp (hm (mem_range.mpr no))
      exact hn ⟨a,eq⟩
    rw [cut_off _ _ _ hn,zero_sub,norm_neg]
    simpa only [dist_zero_right] using (hk n hnk).le
  rw [tendsto_subtype_rng]
  simp only [cut_sum]
  exact (lp.hasSum_single hp x.val).comp (windows i h)

#print axioms cut_sum
#print axioms windows
#print axioms exhaust
end OrbitSeq
