import OrbitSeqMatrix

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open OrbitRows Finset Filter Topology

def BoundedMatrix (M : ℕ → ℕ → ℂ) (b : ℝ) : Prop :=
  (∀ c, ∀ s : Finset ℕ, ∑ r ∈ s, ‖M r c‖ ≤ b) ∧
  (∀ r, ∀ s : Finset ℕ, ∑ c ∈ s, ‖M r c‖ ≤ b)

variable {X : Type} [Fintype X] (i : X ↪ ℕ) (T : Op X)

theorem entry_off_row {r : ℕ} (hr : r ∉ Set.range i) (c : ℕ) :
    entry i T r c = 0 := by
  exact sum_eq_zero fun k _ => if_neg (fun eq => hr ⟨k,eq.symm⟩)

theorem entry_off_col {c : ℕ} (hc : c ∉ Set.range i) (r : ℕ) :
    entry i T r c = 0 := by
  have zero : (fun k => if i k = c then (1:ℂ) else 0) = 0 :=
    funext fun k => if_neg (fun eq => hc ⟨k,eq⟩)
  rw [entry,zero,map_zero]
  simp

theorem entry_on [DecidableEq X] (k l : X) :
    entry i T (i k) (i l) = columns T l k := by
  rw [entry]
  simp only [i.injective.eq_iff,columns]
  simp

theorem finite_support_bound (f : ℕ → ℂ) (z : ∀ n, n ∉ Set.range i → f n = 0)
    (s : Finset ℕ) : ∑ n ∈ s, ‖f n‖ ≤ ∑ k, ‖f (i k)‖ := by
  have eq : ∑ n ∈ s ∩ univ.map i, ‖f n‖ = ∑ n ∈ s, ‖f n‖ := by
    apply sum_subset inter_subset_left
    intro n hn off
    have h : n ∉ Set.range i := by
      rintro ⟨k,rfl⟩
      exact off (mem_inter.mpr ⟨hn,mem_map.mpr ⟨k,mem_univ _,rfl⟩⟩)
    rw [z _ h,norm_zero]
  rw [← eq,← sum_map univ i (fun n => ‖f n‖)]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => norm_nonneg _)

theorem entry_bound [DecidableEq X] {b : ℝ} (hb : 0 ≤ b) (good : Good T b) :
    BoundedMatrix (entry i T) b := by
  constructor
  · intro c s
    by_cases hc : c ∈ Set.range i
    · obtain ⟨k,rfl⟩ := hc
      apply (finite_support_bound i (fun r => entry i T r (i k))
        (fun _ hr => entry_off_row i T hr _) s).trans
      simp only [entry_on]
      exact good.1 k
    simpa only [entry_off_col i T hc,norm_zero,sum_const_zero] using hb
  intro r s
  by_cases hr : r ∈ Set.range i
  · obtain ⟨k,rfl⟩ := hr
    apply (finite_support_bound i (fun c => entry i T (i k) c)
      (fun _ hc => entry_off_col i T hc _) s).trans
    simp only [entry_on]
    exact good.2 k
  simpa only [entry_off_row i T hr,norm_zero,sum_const_zero] using hb

theorem matrix_limit {M : ℕ → ℕ → ℕ → ℂ} {B : ℕ → ℕ → ℂ} {b : ℝ}
    (bound : ∀ m, BoundedMatrix (M m) b)
    (lim : ∀ r c, Tendsto (fun m => M m r c) atTop (𝓝 (B r c))) :
    BoundedMatrix B b := by
  constructor
  · intro c s
    exact le_of_tendsto' (tendsto_finset_sum s (fun r _ => (lim r c).norm))
      (fun m => (bound m).1 c s)
  intro r s
  exact le_of_tendsto' (tendsto_finset_sum s (fun c _ => (lim r c).norm))
    (fun m => (bound m).2 r s)

#print axioms entry_off_row
#print axioms entry_off_col
#print axioms entry_on
#print axioms finite_support_bound
#print axioms entry_bound
#print axioms matrix_limit
end OrbitSeq
