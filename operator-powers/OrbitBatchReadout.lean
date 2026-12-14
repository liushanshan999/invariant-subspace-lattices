import OrbitLaneSignal

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module OrbitField Metric Finset
variable {I E W : Type} [PseudoMetricSpace E] [PseudoMetricSpace W]

def minGap (s : Finset I) (hs : s.Nonempty) (A : I → E → W) (M : I → Set W) (x : E) :=
  s.inf' hs (fun i => infDist (A i x) (M i))

theorem minGap_lip (s : Finset I) (hs : s.Nonempty) (A : I → E → W) (M : I → Set W)
    {L : NNReal} (h : ∀ i ∈ s, LipschitzWith L (A i)) :
    LipschitzWith L (minGap s hs A M) := by
  have side (x y : E) : minGap s hs A M x - minGap s hs A M y ≤ L * dist x y := by
    obtain ⟨i,hi,eq⟩ := s.exists_mem_eq_inf' hs (fun i => infDist (A i y) (M i))
    have diff := ((lipschitz_infDist_pt (M i)).comp (h i hi)).dist_le_mul x y
    simp only [one_mul,Function.comp_apply,Real.dist_eq] at diff
    unfold minGap
    rw [eq]
    exact (sub_le_sub (inf'_le (fun j => infDist (A j x) (M j)) hi) le_rfl).trans
      ((le_abs_self _).trans diff)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨side x y,by rw [dist_comm]; exact side y x⟩

omit [PseudoMetricSpace E] in
theorem minGap_zero (s : Finset I) (hs : s.Nonempty) (A : I → E → W) (M : I → Set W)
    (x : E) (i : I) (hi : i ∈ s) (hx : A i x ∈ M i) : minGap s hs A M x = 0 := by
  exact le_antisymm (inf'_le_of_le _ hi (infDist_zero_of_mem hx).le)
    (Finset.le_inf' _ _ (fun _ _ => infDist_nonneg))

variable {J X Z : Type} [Fintype X] [Fintype Z] {d : ℕ}

/-- Different ideal traces can have different return maps to the start
of the batch. The minimum does not multiply the Lipschitz constant. -/
theorem batch_signal (b : Basis (J × Fin d) ℂ (X → ℂ)) (P : Finset J → Prop)
    (F : (Z → ℂ) →ₗ[ℂ] (X → ℂ)) (a : J) (v : X → ℂ) (hv : v ∈ tail b a 0)
    (s : Finset I) (hs : s.Nonempty) (A : I → (X → ℂ) → W) (M : I → Set W)
    {L : NNReal} (h : ∀ i ∈ s, LipschitzWith L (A i))
    (ret : ∀ J, P J → a ∉ J → ∃ i ∈ s, ∀ x ∈ colours b J 0, A i x ∈ M i)
    {R ε : ℝ} (hr : 0 < R) (he : 0 < ε) :
    let g := fun x => minGap s hs A M (F x)
    ∃ w : Target b P F, w.ε = ε ∧ w.colour = a ∧ w.v = signal R (1/2) g v ∧
      ∀ x, ‖x‖ ≤ R → (∀ i ∈ s, 1 ≤ infDist (A i (F x)) (M i)) → w.v x = v := by
  intro g
  have zero (x : Z → ℂ) (J) (hp : P J) (ha : a ∉ J) (mem : F x ∈ colours b J 0) :
      g x = 0 := by
    obtain ⟨i,hi,hx⟩ := ret J hp ha
    exact minGap_zero s hs A M (F x) i hi (hx _ mem)
  obtain ⟨w,cost,col,eq,on⟩ := signal_target b P F a v hv hr
    (by norm_num : (0:ℝ) < 1/2) he g ((minGap_lip s hs A M h).comp
      F.toContinuousLinearMap.lipschitz) zero
  refine ⟨w,cost,col,eq,?_⟩
  intro x hx sep
  apply on x hx
  rw [show (2:ℝ) * (1/2) = 1 by norm_num]
  exact Finset.le_inf' hs _ sep

#print axioms minGap_lip
#print axioms minGap_zero
#print axioms batch_signal
#check @batch_signal
end OrbitRows.Splice.Geo
