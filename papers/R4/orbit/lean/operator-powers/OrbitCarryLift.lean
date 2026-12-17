import OrbitCarryAction
import OrbitCarryError

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open Module OrbitField OrbitInsert Finset
variable {J X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {d B : ℕ} {δ : ℝ}

/-- One coefficient map for all the inputs, in both sets of coordinates. -/
structure Lift (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X) (B : ℕ)
    (s : Finset ℕ) (P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)) (C C' : Op Y)
    (D D' : (Bool → Op X) → Op Y) (δ : ℝ) : Prop where
  pos : 0 ≤ δ
  sub : ∀ U V, D (U-V) = D U - D V
  sub' : ∀ U V, D' (U-V) = D' U - D' V
  poly : ∀ U, Admissible b T (Ico B d) U →
    ∀ M : ℝ, 0 ≤ M → (∀ k, Good (U k) M) →
      let cost := ∑ j ∈ s, ‖P U j‖
      cost ≤ M*δ ∧
      Good ((∑ j ∈ s, P U j • C^j) - D U) (M*δ-cost) ∧
      Good ((∑ j ∈ s, P U j • C'^j) - D' U) (M*δ-cost)

def remOp (s : Finset ℕ) (P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)) (C : Op Y)
    (D : (Bool → Op X) → Op Y) (U : Bool → Act X) : Op Y :=
  (eval s P C U).toLinearMap - D (raw U)

variable {b : Basis (J × Fin d) ℂ (X → ℂ)} {T : Op X}
    {s : Finset ℕ} {P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)}
    {C C' : Op Y} {D D' : (Bool → Op X) → Op Y}
    {U : (X → ℂ) → Act X} {A : ℝ}

omit [DecidableEq X] [DecidableEq Y] in
theorem rem_sub (hs : ∀ f g, D (f-g) = D f - D g) (f g : Bool → Act X) :
    remOp s P C D (f-g) = remOp s P C D f - remOp s P C D g := by
  rw [remOp,remOp,remOp,map_sub,show raw (f-g) = raw f - raw g from rfl,hs,sub_sub_sub_comm]
  rfl

theorem Lift.errors (h : Lift b T B s P C C' D D' δ)
    (f : Bool → Act X) (wf : ∀ k, Window b T B (f k)) (ha : 0 ≤ A)
    (hf : ∀ k, ‖f k‖ ≤ A) :
    let M := (Fintype.card X : ℝ) * A * δ
    (∑ j ∈ s, ‖P (raw f) j‖) ≤ M ∧ Good (remOp s P C D f) M ∧
      Good (remOp s P C' D' f) M := by
  obtain ⟨c,u,v⟩ := h.poly (raw f) (window_pair b T f wf)
    (Fintype.card X * A) (by positivity) (fun k => old_price _ (hf k))
  have le := sub_le_self ((Fintype.card X : ℝ) * A * δ)
    (sum_nonneg (s := s) (fun j _ => norm_nonneg (P (raw f) j)))
  exact ⟨c,Bound.mono u le,Bound.mono v le⟩

theorem Lift.variation (h : Lift b T B s P C C' D D' δ)
    (f g : Bool → Act X) (wf : ∀ k, Window b T B (f k)) (wg : ∀ k, Window b T B (g k))
    (ha : 0 ≤ A) (hf : ∀ k, ‖f k - g k‖ ≤ A) :
    let M := (Fintype.card X : ℝ) * A * δ
    Good (remOp s P C D f - remOp s P C D g) M ∧
      Good (remOp s P C' D' f - remOp s P C' D' g) M := by
  have r := (h.errors (f-g) (fun k => window_sub (wf k) (wg k)) ha hf).2
  rw [rem_sub h.sub,rem_sub h.sub'] at r
  exact r

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A test norm may be in either chart: both row/column estimates are
available at the same price, including for a difference of inputs. -/
def Tests (G : (Y → ℂ) →ₗ[ℂ] W) (s : Finset ℕ)
    (P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)) (C C' : Op Y)
    (D D' : (Bool → Op X) → Op Y) : Prop :=
  ∀ f g : Bool → Act X, ∀ M : ℝ, 0 ≤ M →
    Good (remOp s P C D f - remOp s P C D g) M →
    Good (remOp s P C' D' f - remOp s P C' D' g) M →
    ∀ v, ‖G ((remOp s P C D f - remOp s P C D g) v)‖ ≤ M * ‖G v‖

omit [DecidableEq X] [DecidableEq Y] in
theorem rem_zero (hs : ∀ f g, D (f-g) = D f - D g) :
    remOp s P C D 0 = 0 := by
  have h := rem_sub (s := s) (P := P) (C := C) hs 0 0
  simpa only [sub_self] using h

theorem Lift.measured (h : Lift b T B s P C C' D D' δ)
    {G : (Y → ℂ) →ₗ[ℂ] W} (test : Tests G s P C C' D D')
    (F : Bool → (Y → ℂ) → X → ℂ) {L : ℝ} (hl : 0 ≤ L)
    (hf : ∀ k x y, ‖F k x - F k y‖ ≤ L * ‖G (x-y)‖)
    (ha : 0 ≤ A) (hu : TinyVector U A) (wu : ∀ x, Window b T B (U x)) :
    let R := fun z => remOp s P C D (ends F U z)
    let M := Fintype.card X * A * δ
    (∀ x v, ‖G (R x v)‖ ≤ M * ‖G v‖) ∧
    (∀ x y v, ‖G ((R x - R y) v)‖ ≤ M * L * ‖G (x-y)‖ * ‖G v‖) := by
  have hd := h.pos
  intro R M
  constructor
  · intro x
    obtain ⟨_,a,e⟩ := h.errors (ends F U x) (fun _ => wu _) ha (fun _ => hu.1 _)
    have t := test (ends F U x) 0 M (by unfold M; positivity)
    rw [rem_zero h.sub,rem_zero h.sub',sub_zero,sub_zero] at t
    exact t a e
  intro x y
  have hh (k : Bool) : ‖ends F U x k - ends F U y k‖ ≤ A * (L * ‖G (x-y)‖) := by
    apply (hu.2 (F k x) (F k y)).trans
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hf k x y) ha
  have t := h.variation (ends F U x) (ends F U y) (fun _ => wu _) (fun _ => wu _)
    (by positivity : 0 ≤ A * (L * ‖G (x-y)‖)) hh
  dsimp only at t
  rw [show (Fintype.card X : ℝ) * (A * (L * ‖G (x-y)‖)) * δ = M*L*‖G (x-y)‖ by
    unfold M; ring] at t
  exact test _ _ _ (by unfold M; positivity) t.1 t.2

#print axioms rem_sub
#print axioms Lift.errors
#print axioms Lift.variation
#print axioms rem_zero
#print axioms Lift.measured
#check @Lift.measured
end OrbitRows.Splice.Geo.Carry
