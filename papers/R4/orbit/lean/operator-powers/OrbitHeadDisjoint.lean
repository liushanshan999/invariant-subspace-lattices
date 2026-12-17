import OrbitSeqTower

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open Finset
open scoped ENNReal
variable (p : Scale) {I : Type} [Fintype I] (u v : I ↪ ℕ)

/-- A pair of disjoint finite readings charges the larger window only once. -/
theorem pair_read (hp : p.val ≠ ∞) {K : Type} [Fintype K] (j : K ↪ ℕ)
    (hu : Set.range u ⊆ Set.range j) (hv : Set.range v ⊆ Set.range j)
    (hd : ∀ k, v k ∉ Set.range u) (x : Space p) :
    size p (read p v x) ^ p.val.toReal + size p (read p u x) ^ p.val.toReal ≤
      size p (read p j x) ^ p.val.toReal := by
  let W (n : ℕ) := ‖coord p n x‖ ^ p.val.toReal
  have e {D : Type} [Fintype D] (i : D ↪ ℕ) :
      size p (read p i x) ^ p.val.toReal = ∑ k ∈ univ.map i, W k := by
    rw [size_pow p hp,sum_map]
    rfl
  have dis : Disjoint (univ.map v) (univ.map u) := by
    apply Finset.disjoint_left.mpr
    intro n hn h
    obtain ⟨l,_,rfl⟩ := mem_map.mp hn
    obtain ⟨k,_,hk⟩ := mem_map.mp h
    exact hd l ⟨k,hk⟩
  have sub : univ.map v ∪ univ.map u ⊆ univ.map j := by
    intro n hn
    have hj : n ∈ Set.range j := by
      rcases mem_union.mp hn with h|h
      · obtain ⟨k,_,hk⟩ := mem_map.mp h
        exact hv ⟨k,hk⟩
      obtain ⟨k,_,hk⟩ := mem_map.mp h
      exact hu ⟨k,hk⟩
    obtain ⟨k,hk⟩ := hj
    exact mem_map.mpr ⟨k,mem_univ _,hk⟩
  rw [e,e,e,← sum_union dis]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _)

namespace Windows
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] (a : Windows X)

/-- Telescoping physical masses gives summability without any uniform
operator estimate on the auxiliary identifications. -/
theorem fresh_sum (hp : p.val ≠ ∞) (j : ∀ n, X n ↪ ℕ)
    (inside : ∀ n, Set.range (j n) ⊆ Set.range (a.i (n+1)))
    (fresh : ∀ n k, j n k ∉ Set.range (a.i n)) (x : Space p) :
    Summable fun n => size p (read p (j n) x) ^ p.val.toReal := by
  let mass (n : ℕ) := size p (read p (a.i n) x) ^ p.val.toReal
  apply summable_of_sum_range_le (c := ‖x‖ ^ p.val.toReal)
    (fun _ => Real.rpow_nonneg (size_nonneg _ _) _)
  intro n
  have h (k : ℕ) : size p (read p (j k) x) ^ p.val.toReal ≤ mass (k+1) - mass k :=
    le_sub_iff_add_le.mpr (pair_read p (a.i k) (j k) hp _ (a.nested (Nat.le_succ k))
      (inside k) (fresh k) x)
  apply (sum_le_sum fun k (_ : k ∈ range n) => h k).trans
  rw [sum_range_sub]
  exact (sub_le_self _ (Real.rpow_nonneg (size_nonneg _ _) _)).trans
    (Real.rpow_le_rpow (size_nonneg _ _) (read_le p (a.i n) x) ENNReal.toReal_nonneg)

end Windows
#print axioms pair_read
#print axioms Windows.fresh_sum
end OrbitSeq
