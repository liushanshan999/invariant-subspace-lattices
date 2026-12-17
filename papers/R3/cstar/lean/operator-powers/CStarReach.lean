import CStarUniform

set_option autoImplicit false
noncomputable section
namespace Recut
open Filter Topology Set
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

theorem reach (p : ℝ → B) (hp : ContinuousOn p (Icc 0 1))
    (P : B → Prop) (start : P (p 0)) {r : ℝ} (hr : 0 < r)
    (move : ∀ t ∈ Icc (0:ℝ) 1, P (p t) → ∀ b, dist b (p t) < r → P b) :
    P (p 1) := by
  let X := Icc (0:ℝ) 1
  let f : X → B := X.restrict p
  have cf : Continuous f := continuousOn_iff_continuous_restrict.mp hp
  let S := {t : X | P (f t)}
  have sopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    filter_upwards [cf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f t) hr)]
      with u hu using move t.val t.property ht (f u) hu
  have copen : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    filter_upwards [cf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f t) hr)]
      with u hu
    exact fun h => ht (move u.val u.property h (f t) (by rw [dist_comm]; exact hu))
  have cl : IsClopen S := ⟨isOpen_compl_iff.mp copen,sopen⟩
  have ne : S.Nonempty := ⟨⟨0,left_mem_Icc.mpr zero_le_one⟩,start⟩
  have full := (isClopen_iff.mp cl).resolve_left ne.ne_empty
  have endpt : (⟨1,right_mem_Icc.mpr zero_le_one⟩ : X) ∈ S := by rw [full]; exact mem_univ _
  exact endpt

variable [Nontrivial A] [Nontrivial B]

theorem works_list (π : A →⋆ₐ[ℂ] B) (surj : Function.Surjective π)
    (p : ℝ → B) (hp : ContinuousOn p (Icc 0 1)) (R : ℝ)
    (F : Finset (ℕ × ℝ)) (ok : ∀ v ∈ F, ∀ t ∈ Icc (0:ℝ) 1, ‖p t ^ v.1‖ < v.2) :
    Works π p R (fun x => ∀ v ∈ F, ‖x ^ v.1‖ < v.2) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,fun _ _ _ _ _ _ _ _ _ _ => Eventually.of_forall (by simp)⟩
  | @insert v F _ ih =>
    have s := test_works π surj p hp R 0 v.1 v.2
      (by simpa only [map_zero,sub_zero] using ok v (Finset.mem_insert_self _ _))
    simp only [sub_zero] at s
    simp only [Finset.forall_mem_insert]
    exact s.and (ih (fun z hz => ok z (Finset.mem_insert_of_mem hz)))

#print axioms reach
#print axioms works_list
end Recut
