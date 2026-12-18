import OrbitHeadOutput
import OrbitSeqBlocks

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
open Finset
open scoped ENNReal
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} {f : a.Palette J P} {r : f.Corrections} {w : r.Frames}
    (d : w.Doubles) (p : Scale)

theorem insert_off (n : ℕ) (z : Space p) {k : ℕ} (hk : k ∉ Set.range (d.j n)) :
    coord p k (d.insertAt p n z) = 0 := by
  exact coord_put_off p (d.j n) ((d.t n : ℂ) • w.G n (read p (a.i n) z)) hk

theorem apart {i j : ℕ} (hne : i ≠ j) (u v : Space p) (k : ℕ) :
    coord p k (d.insertAt p i u) = 0 ∨ coord p k (d.insertAt p j v) = 0 := by
  by_cases hi : k ∈ Set.range (d.j i)
  · right
    apply d.insert_off
    intro hj
    rcases lt_or_gt_of_ne hne with h|h
    · obtain ⟨x,rfl⟩ := hj
      exact d.fresh j x (a.nested (Nat.succ_le_of_lt h) (d.inside i hi))
    obtain ⟨x,rfl⟩ := hi
    exact d.fresh i x (a.nested (Nat.succ_le_of_lt h) (d.inside j hj))
  exact Or.inl (d.insert_off p i u hi)

theorem finite_disjoint (hp : p.val ≠ ∞) (N m : ℕ) (z : ℕ → Space p) :
    ‖∑ j ∈ Ico N m, d.insertAt p j (z j)‖ ^ p.val.toReal =
      ∑ j ∈ Ico N m, ‖d.insertAt p j (z j)‖ ^ p.val.toReal := by
  let v := fun j => read p (a.i m) (d.insertAt p j (z j))
  have he (j) (hj : j ∈ Ico N m) : put p (a.i m) (v j) = d.insertAt p j (z j) := by
    change put p (a.i m) (read p (a.i m) (put p (d.j j)
      ((d.t j : ℂ) • w.G j (read p (a.i j) (z j))))) = _
    rw [read_link,put_link _ _ _ ((d.inside j).trans (a.nested (mem_Ico.mp hj).2))]
    rfl
  have hh : put p (a.i m) (∑ j ∈ Ico N m, v j) =
      ∑ j ∈ Ico N m, d.insertAt p j (z j) := by
    rw [map_sum]
    exact sum_congr rfl he
  rw [← hh,put_norm,block_disjoint p (Ico N m) v (fun i _ j _ hij x =>
    d.apart p hij (z i) (z j) (a.i m x)) hp]
  refine sum_congr rfl fun j hj => ?_
  rw [← put_norm p (a.i m),he j hj]

theorem sup_disjoint (N m : ℕ) (z : ℕ → Space supScale) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ j ∈ Ico N m, ‖d.insertAt supScale j (z j)‖ ≤ b) :
    ‖∑ j ∈ Ico N m, d.insertAt supScale j (z j)‖ ≤ b := by
  apply lp.norm_le_of_forall_le
    (f := (∑ j ∈ Ico N m, d.insertAt supScale j (z j)).val) hb
  intro k
  change ‖coord supScale k (∑ j ∈ Ico N m, d.insertAt supScale j (z j))‖ ≤ b
  rw [map_sum]
  by_cases hk : ∃ i ∈ Ico N m, coord supScale k (d.insertAt supScale i (z i)) ≠ 0
  · obtain ⟨i,hi,hki⟩ := hk
    rw [sum_eq_single_of_mem i hi]
    · exact (coord_le _ _ k).trans (h i hi)
    exact fun j _ hji => (d.apart supScale hji (z j) (z i) k).resolve_right hki
  push_neg at hk
  rw [sum_eq_zero hk,norm_zero]
  exact hb

#print axioms insert_off
#print axioms apart
#print axioms finite_disjoint
#print axioms sup_disjoint
end OrbitSeq.Windows.Palette.Corrections.Frames.Doubles
