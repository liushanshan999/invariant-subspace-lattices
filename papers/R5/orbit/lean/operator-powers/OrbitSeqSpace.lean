import OrbitRows
import Mathlib.Analysis.Normed.Lp.lpSpace

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open Filter Topology
open scoped ENNReal

/-- The largest scale denotes `c₀`, not the whole space of bounded sequences. -/
abbrev Scale := {p : ℝ≥0∞ // 1 ≤ p}
def supScale : Scale := ⟨⊤,le_top⟩
instance : Nonempty Scale := ⟨supScale⟩
variable (p : Scale)
instance scaleFact : Fact (1 ≤ p.val) := ⟨p.property⟩

theorem positive : 0 < p.val := zero_lt_one.trans_le p.property

theorem real_one_le (hp : p.val ≠ ∞) : 1 ≤ p.val.toReal := by
  simpa using ENNReal.toReal_mono hp p.property

abbrev Ambient := lp (fun _ : ℕ => ℂ) p.val

def nullSub : Submodule ℂ (Ambient p) where
  carrier := {x | Tendsto (fun i => x i) atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro x y hx hy
    change Tendsto (fun i => x i) atTop (𝓝 0) at hx
    change Tendsto (fun i => y i) atTop (𝓝 0) at hy
    exact (zero_add (0 : ℂ)) ▸ hx.add hy
  smul_mem' := by
    intro z x hx
    change Tendsto (fun i => x i) atTop (𝓝 0) at hx
    simpa only [smul_zero] using hx.const_smul z

theorem null_closed : IsClosed (nullSub p : Set (Ambient p)) := by
  apply isClosed_of_closure_subset
  intro x hx
  change Tendsto (fun i => x i) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx _ (half_pos he)
  change Tendsto (fun i => y i) atTop (𝓝 0) at hy
  filter_upwards [Metric.tendsto_nhds.mp hy _ (half_pos he)] with i hi
  have hh : dist (x i) (y i) ≤ dist x y := by
    rw [dist_eq_norm,dist_eq_norm]
    exact lp.norm_apply_le_norm (positive p).ne' (x-y) i
  exact (dist_triangle _ (y i) _).trans_lt
    ((add_lt_add (hh.trans_lt hxy) hi).trans_eq (add_halves ε))

/-- No restriction of the `lp` model occurs at a finite exponent. -/
theorem finite_full (hp : p.val ≠ ∞) : nullSub p = ⊤ := by
  apply top_unique
  intro x _
  change Tendsto (fun i => x i) atTop (𝓝 0)
  have h : 0 < p.val.toReal := zero_lt_one.trans_le (real_one_le p hp)
  have hx := ((lp.memℓp x).summable h).tendsto_atTop_zero
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hx.eventually (gt_mem_nhds (Real.rpow_pos_of_pos he p.val.toReal))] with i hi
  rw [dist_zero_right]
  exact (Real.rpow_lt_rpow_iff (norm_nonneg _) he.le h).mp hi

abbrev Space := ↥(nullSub p)

instance spaceComplete : CompleteSpace (Space p) := (null_closed p).completeSpace_coe

def coord (i : ℕ) : Space p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x : Space p => x.val i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by rw [one_mul]; exact lp.norm_apply_le_norm (positive p).ne' x.val i)

theorem coord_le (x : Space p) (i : ℕ) : ‖coord p i x‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (positive p).ne' x.val i

theorem ext {x y : Space p} (h : ∀ i, coord p i x = coord p i y) : x = y :=
  Subtype.ext (lp.ext (funext h))

def vec (i : ℕ) : Space p :=
  ⟨lp.single (E := fun _ : ℕ => ℂ) p.val i 1,by
    change Tendsto (fun j => lp.single (E := fun _ : ℕ => ℂ) p.val i 1 j) atTop (𝓝 0)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with j hj
    exact (lp.single_apply_ne (E := fun _ : ℕ => ℂ) p.val i 1 hj.ne').symm⟩

theorem coord_vec (i j : ℕ) : coord p i (vec p j) = if i = j then 1 else 0 := by
  change lp.single (E := fun _ : ℕ => ℂ) p.val j 1 i = _
  by_cases h : i = j
  · subst i; rw [if_pos rfl,lp.single_apply_self]
  rw [if_neg h,lp.single_apply_ne _ _ _ h]

theorem vec_norm (i : ℕ) : ‖vec p i‖ = 1 := by
  change ‖lp.single (E := fun _ : ℕ => ℂ) p.val i 1‖ = _
  rw [lp.norm_single (positive p),norm_one]

#print axioms positive
#print axioms real_one_le
#print axioms null_closed
#print axioms finite_full
#print axioms coord_le
#print axioms ext
#print axioms coord_vec
#print axioms vec_norm
end OrbitSeq
