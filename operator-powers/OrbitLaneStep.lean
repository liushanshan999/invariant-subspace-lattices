import OrbitLanePlan

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build OrbitInsert OrbitField Finset
variable {J X Y E : Type} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    [PseudoMetricSpace E] {d m : ℕ}

/-- The tolerances are chosen from the old readout, before the new
geometry. The input itself need not be bounded, even on the whole layer. -/
theorem write_step (b : Basis (J × Fin d) ℂ (X → ℂ))
    {P : Finset J → Prop} (hp : P ∅) (q : Fin m → Rule J) (hq : CompleteRules P q)
    (a : J) (u v : E → X → ℂ) {L : NNReal} (hu : LipschitzWith L u)
    (hv : BoundedField v) (src : ∀ x, v x ∈ tail b a 0)
    {K : Set E} (hc : IsCompact K) (supp : ∀ x, v x ≠ 0 → x ∈ K)
    (avoid : ∀ x ∈ K, ∀ I, P I → a ∉ I → u x ∉ colours b I 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c B : ℕ} [Fintype Y] [Nonempty (Place J Y d c B m)],
    ∀ (f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ)) (T : Op (Place J Y d c B m))
      (p : Basis (J × Fin (sizeOfStep d c B m)) ℂ (Place J Y d c B m → ℂ)),
      Extends p T → 0 < d*c →
      ∀ {η : ℝ}, 0 ≤ η → η ≤ δ → Output b f q c B (d*c+2) (B+2*(d*c-1)) η T p →
      ∀ F : (Place J Y d c B m → ℂ) →ₗ[ℂ] (X → ℂ),
      (∀ j, ∀ w ∈ tail p j 0, F ((T^(d*c)) w) = 0) →
      (∀ j, ∀ w ∈ tail p j 0, F w ∈ tail b j 0) →
      ∀ (z : E → Place J Y d c B m → ℂ) {M : NNReal}, LipschitzWith M z →
      (∀ x, v x ≠ 0 → F (z x) = u x) →
      ∃ U : E → Act (Place J Y d c B m), Action p T B U ∧
        (∀ x, v x = 0 → U x = 0) ∧
        TinyVector (fun x => includeOld _ _ (putEnd b f c B true (v x)) - U x (z x)) ε := by
  obtain ⟨δ,hd,A,ha,cost,y,eq,plan⟩ := plan_write b hp q hq a u v hu hv src hc supp avoid he
  refine ⟨δ,hd,?_⟩
  intro c B _ _ f T p ht hn η hη le out F kill pres z M hz read
  obtain ⟨z',hz',same⟩ := clip_input hc z hz
  have agree (x : E) (hx : v x ≠ 0) : F (z' x) = y x := by
    rw [same x (supp x hx),read x hx,eq x (supp x hx)]
  obtain ⟨U,hu',off,err⟩ := write_ready b q _ y v plan f T p ht hn hη
    (half_pos he) out F kill pres z' hz' agree
  have eval (x : E) : U x (z' x) = U x (z x) := by
    by_cases h : v x = 0
    · rw [off x h]; rfl
    rw [same x (supp x h)]
  refine ⟨U,hu',off,?_⟩
  simp only [eval] at err
  exact relax err ((add_le_add le_rfl (mul_le_mul_of_nonneg_right le ha)).trans cost)

#print axioms write_step
#check @write_step
end OrbitRows.Splice.Geo
