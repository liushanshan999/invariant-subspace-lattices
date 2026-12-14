import OrbitLaneSignal

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module OrbitField OrbitInsert Metric
variable {J X Y : Type} [Fintype J] [DecidableEq J] [Fintype X] [Fintype Y]
    {d : ℕ} (b : Basis (J × Fin d) ℂ (X → ℂ)) (P : Finset J → Prop)

def missed (a : J) : Set (X → ℂ) :=
  ⋃ I ∈ {I : Finset J | P I ∧ a ∉ I}, (colours b I 0 : Set (X → ℂ))

omit [DecidableEq J] in
theorem missed_closed (a : J) : IsClosed (missed b P a) :=
  (Set.toFinite _).isClosed_biUnion fun I _ => (colours b I 0).closed_of_finiteDimensional

omit [Fintype X] [Fintype J] in
theorem misses_basis (a : J) (i : Fin d) : b (a,i) ∉ missed b P a := by
  intro h
  obtain ⟨I,hI,mem⟩ := Set.mem_iUnion₂.mp h
  have zero : colours b I 0 ≤ LinearMap.ker (proj b a) := by
    apply colours_le
    intro j hj v hv
    have ne : j ≠ a := fun e => hI.2 (e ▸ hj)
    exact (proj_tail b a j v hv).trans (if_neg ne)
  have hz : proj b a (b (a,i)) = 0 := zero mem
  rw [proj_basis,if_pos rfl] at hz
  exact b.ne_zero _ hz

/-- Every old basis vector gives an actual nonzero writing request.
At every input in the inner ball whose front is sufficiently separated,
the prescribed target is exactly that vector. -/
theorem distance_target (hp : P ∅) (f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ))
    (c B m : ℕ) (a : J) (i : Fin d) {ε : ℝ} (he : 0 < ε) :
    let F := front b f c B m
    let x := includeOld _ (Slots J m (d*c+2)) (putEnd b f c B false (b (a,i)))
    ∃ R t : ℝ, 0 < R ∧ 0 < t ∧ ∃ w : Target b P F,
      w.ε = ε ∧ w.colour = a ∧ w.v x = b (a,i) ∧
      ∀ y, ‖y‖ ≤ R → 2*t ≤ infDist (F y) (missed b P a) → w.v y = b (a,i) := by
  intro F x
  have eq : F x = b (a,i) := by
    change readEnd b f c B false (putEnd b f c B false (b (a,i))) = _
    rw [read_put,if_pos rfl]
  have ne : (missed b P a).Nonempty :=
    ⟨0,Set.mem_iUnion₂.mpr ⟨∅,⟨hp,Finset.notMem_empty a⟩,Submodule.zero_mem _⟩⟩
  let g := fun y => infDist (F y) (missed b P a)
  have pos : 0 < g x := by
    unfold g
    rw [eq]
    exact ((missed_closed b P a).notMem_iff_infDist_pos ne).mp (misses_basis b P a i)
  have zero (y) (I) (hi : P I) (ha : a ∉ I) (h : F y ∈ colours b I 0) : g y = 0 :=
    infDist_zero_of_mem (Set.mem_iUnion₂.mpr ⟨I,⟨hi,ha⟩,h⟩)
  have hr : 0 < ‖x‖+1 := by positivity
  obtain ⟨w,cost,col,_,on⟩ := signal_target b P F a (b (a,i))
    (mem_tail b a i (Nat.zero_le _)) hr (half_pos pos) he g
    ((lipschitz_infDist_pt _).comp F.toContinuousLinearMap.lipschitz) zero
  exact ⟨_,_,hr,half_pos pos,w,cost,col,on x (by linarith) (by linarith),on⟩

#print axioms missed_closed
#print axioms misses_basis
#print axioms distance_target
#check @distance_target
end OrbitRows.Splice.Geo
