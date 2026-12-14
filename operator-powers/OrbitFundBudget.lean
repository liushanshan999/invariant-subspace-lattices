import OrbitRoundSpend
import OrbitHeadTrace
import OrbitSplice

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Fund
open OrbitRows OrbitRows.Splice Module Finset Filter Topology

/-- Even an empty label set is allowed. The estimate is uniform over
the finitely many tests on this layer, not over all the layers. -/
theorem pick_bound {J X P : Type} [Fintype J] [Fintype X] [DecidableEq X] {d : ℕ}
    (l : J ↪ P) (b : Basis (J × Fin d) ℂ (X → ℂ)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i ∈ univ.map l, Good (pick l b i) D := by
  choose K pos test _ using fun j : J => bound_pair b b (pick l b (l j)) 0
  refine ⟨∑ j, K j,sum_nonneg (fun j _ => pos j),?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  exact Bound.mono (test j) (single_le_sum (fun k _ => pos k) hj)

def next (prev charge : ℝ) := min prev (1 / (1 + charge))

theorem next_bounds {prev charge : ℝ} (hp : 0 < prev) (hc : 0 ≤ charge) :
    0 < next prev charge ∧ next prev charge ≤ prev ∧ next prev charge ≤ 1 / (1 + charge) :=
  ⟨lt_min hp (one_div_pos.mpr (add_pos_of_pos_of_nonneg one_pos hc)),
    min_le_left _ _,min_le_right _ _⟩

variable (charge cap : ℕ → ℝ) (hc : ∀ n, 0 ≤ charge n) (hp : ∀ n, 0 < cap n)
    (hm : Antitone cap) (hb : ∀ n, cap n ≤ 1 / (1 + charge n))

include hc hp hm hb in
theorem charged (n : ℕ) : charge n * Round.b cap n ≤ (1/2:ℝ)^(n+4) := by
  have pos := add_pos_of_pos_of_nonneg one_pos (hc n)
  have h := Round.remaining cap hp n (one_div_pos.mpr pos).le
    (fun j hj => (min_le_left _ _).trans ((hm hj).trans (hb n)))
  calc
    _ ≤ charge n * ((1/2:ℝ)^(n+4) * (1/(1+charge n))) := mul_le_mul_of_nonneg_left h (hc n)
    _ = (1/2:ℝ)^(n+4) * (charge n/(1+charge n)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((div_le_one pos).mpr (le_add_of_nonneg_left zero_le_one))

include hc hp hm hb in
theorem decay : Tendsto (fun n => charge n * Round.b cap n) atTop (𝓝 0) :=
  squeeze_zero (fun n => mul_nonneg (hc n) (Round.nonneg cap hp n))
    (charged charge cap hc hp hm hb)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp
      (tendsto_add_atTop_nat 4))

theorem budget (J : ℕ → Type) [∀ n, Fintype (J n)] (D cap : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ D n) (hp : ∀ n, 0 < cap n) (hm : Antitone cap)
    (hb : ∀ n, cap n ≤ 1 / (1 + Fintype.card (J n) * D n)) :
    Tendsto (fun n => Fintype.card (J n) * D n * Round.b cap n) atTop (𝓝 0) :=
  decay _ cap (fun n => mul_nonneg (Nat.cast_nonneg _) (hd n)) hp hm hb

#print axioms pick_bound
#print axioms next_bounds
#print axioms charged
#print axioms decay
#print axioms budget
end OrbitSeq.Fund
