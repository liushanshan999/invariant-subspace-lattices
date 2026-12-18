import OrbitSeqFinite

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open Finset Filter Topology
open scoped ENNReal

variable (p : Scale) {X Y : Type} [Fintype X] [Fintype Y] (i : X ↪ ℕ) (j : Y ↪ ℕ)

theorem read_le (x : Space p) : size p (read p i x) ≤ ‖x‖ := by
  by_cases hp : p.val = ∞
  · have eq : p = supScale := Subtype.ext hp
    subst p
    rw [size_sup]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => coord_le _ x (i k)
  have h := zero_lt_one.trans_le (real_one_le p hp)
  rw [← Real.rpow_le_rpow_iff (size_nonneg _ _) (norm_nonneg _) h,size_pow p hp]
  have e := lp.sum_rpow_le_norm_rpow h x.val (univ.map i)
  rw [sum_map] at e
  exact e

theorem put_norm (v : X → ℂ) : ‖put p i v‖ = size p v := by
  apply le_antisymm _ (by simpa only [read_put] using read_le p i (put p i v))
  by_cases hp : p.val = ∞
  · have eq : p = supScale := Subtype.ext hp
    subst p
    rw [size_sup]
    apply lp.norm_le_of_forall_le (f := (put supScale i v).val) (norm_nonneg _)
    intro n
    change ‖coord supScale n (put supScale i v)‖ ≤ ‖v‖
    by_cases hn : n ∈ Set.range i
    · obtain ⟨k,rfl⟩ := hn
      rw [coord_put_on]
      exact norm_le_pi_norm v k
    rw [coord_put_off _ _ _ hn,norm_zero]
    exact norm_nonneg _
  have h := zero_lt_one.trans_le (real_one_le p hp)
  have fin := lp.hasSum_norm h (put p i v).val
  have hh (n : ℕ) (hn : n ∉ univ.map i) :
      ‖coord p n (put p i v)‖ ^ p.val.toReal = 0 := by
    have off : n ∉ Set.range i := by
      rintro ⟨k,rfl⟩
      exact hn (mem_map.mpr ⟨k,mem_univ _,rfl⟩)
    rw [coord_put_off _ _ _ off,norm_zero,Real.zero_rpow h.ne']
  have eq := fin.unique (hasSum_sum_of_ne_finset_zero hh)
  rw [sum_map] at eq
  change ‖put p i v‖ ^ p.val.toReal =
    ∑ k, ‖coord p (i k) (put p i v)‖ ^ p.val.toReal at eq
  simp only [coord_put_on] at eq
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (size_nonneg _ _) h,size_pow p hp]
  exact eq.le

theorem cut_le (x : Space p) : ‖cut p i x‖ ≤ ‖x‖ := by
  rw [cut,ContinuousLinearMap.comp_apply,put_norm]
  exact read_le p i x

theorem cut_norm : ‖cut p i‖ ≤ 1 :=
  (cut p i).opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact cut_le _ _ _

theorem cut_nested (h : Set.range i ⊆ Set.range j) (x : Space p) :
    cut p i (cut p j x) = cut p i x ∧ cut p j (cut p i x) = cut p i x := by
  constructor
  · apply ext
    intro n
    by_cases hn : n ∈ Set.range i
    · rw [cut_on _ _ _ hn,cut_on _ _ _ hn,cut_on _ _ _ (h hn)]
    rw [cut_off _ _ _ hn,cut_off _ _ _ hn]
  apply ext
  intro n
  by_cases hn : n ∈ Set.range j
  · rw [cut_on _ _ _ hn]
  rw [cut_off _ _ _ hn,cut_off _ _ _ (fun ht => hn (h ht))]

theorem cut_idem (x : Space p) : cut p i (cut p i x) = cut p i x :=
  (cut_nested p i i Set.Subset.rfl x).1

#print axioms read_le
#print axioms put_norm
#print axioms cut_le
#print axioms cut_norm
#print axioms cut_nested
#print axioms cut_idem
end OrbitSeq
