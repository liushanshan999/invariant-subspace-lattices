import OrbitLaneStep

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module OrbitField OrbitInsert Finset Build
variable {J X Z Y I : Type} [Fintype J] [DecidableEq J] [Fintype X] [Fintype Z]
    [Fintype Y] {d c m B : ℕ}

structure Target (b : Basis (J × Fin d) ℂ (X → ℂ)) (P : Finset J → Prop)
    (F : (Z → ℂ) →ₗ[ℂ] (X → ℂ)) where
  colour : J
  v : (Z → ℂ) → X → ℂ
  reg : BoundedField v
  src : ∀ x, v x ∈ tail b colour 0
  K : Set (Z → ℂ)
  compact : IsCompact K
  supp : ∀ x, v x ≠ 0 → x ∈ K
  avoid : ∀ x ∈ K, ∀ A, P A → colour ∉ A → F x ∉ colours b A 0
  ε : ℝ
  pos : 0 < ε

theorem common_tolerance (s : Finset I) (δ : I → ℝ) (hd : ∀ i, 0 < δ i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i ∈ s, t ≤ δ i := by
  by_cases h : s.Nonempty
  · obtain ⟨i,_,e⟩ := s.exists_min_image δ h
    exact ⟨δ i,hd i,e⟩
  exact ⟨1,one_pos,by simp [not_nonempty_iff_eq_empty.mp h]⟩

variable [DecidableEq X] [Nonempty (Place J Y d c B m)] [Fintype I]

def front (b : Basis (J × Fin d) ℂ (X → ℂ)) (f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ))
    (c B m : ℕ) : (Place J Y d c B m → ℂ) →ₗ[ℂ] (X → ℂ) :=
  (readEnd b f c B false).comp (crop _ _)

def delivered (b : Basis (J × Fin d) ℂ (X → ℂ)) (P : Finset J → Prop)
    (f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ))
    (T : Op (Place J Y d c B m))
    (p : Basis (J × Fin (sizeOfStep d c B m)) ℂ (Place J Y d c B m → ℂ))
    (w : Target b P (front b f c B m)) : Prop :=
  ∃ U : (Place J Y d c B m → ℂ) → Act (Place J Y d c B m), Action p T B U ∧
    (∀ x, w.v x = 0 → U x = 0) ∧
    TinyVector (fun x => includeOld _ _ (putEnd b f c B true (w.v x)) - U x x) w.ε

theorem serve (b : Basis (J × Fin d) ℂ (X → ℂ)) {P : Finset J → Prop}
    (hp : P ∅) (q : Fin m → Rule J) (hq : CompleteRules P q)
    (f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ))
    (w : I → Target b P (front b f c B m)) (hn : 0 < d*c) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (T : Op (Place J Y d c B m))
      (p : Basis (J × Fin (sizeOfStep d c B m)) ℂ (Place J Y d c B m → ℂ)),
      Extends p T → Output b f q c B (d*c+2) (B+2*(d*c-1)) δ T p →
      (∀ j, ∀ x ∈ tail p j 0, front b f c B m ((T^(d*c)) x) = 0) →
      (∀ j, ∀ x ∈ tail p j 0, front b f c B m x ∈ tail b j 0) →
      ∀ i, delivered b P f T p (w i) := by
  let F := front b f c B m
  have step := fun i => write_step (Y := Y) b hp q hq (w i).colour F (w i).v
    F.toContinuousLinearMap.lipschitz (w i).reg (w i).src (w i).compact
    (w i).supp (w i).avoid (w i).pos
  choose cost pos run using step
  obtain ⟨δ,hd,all⟩ := common_tolerance univ cost pos
  refine ⟨δ,hd,?_⟩
  intro T p ht out kill pres i
  exact run i f T p ht hn hd.le (all i (mem_univ _)) out F kill pres
    id (show LipschitzWith 1 id from LipschitzWith.of_dist_le_mul (by simp)) (fun _ _ => rfl)

#print axioms common_tolerance
#print axioms serve
#check @serve
end OrbitRows.Splice.Geo
