import OrbitCarryLift

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open Module OrbitField OrbitInsert Finset
variable {J X Y W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {d B : ℕ} {δ : ℝ}
    {b : Basis (J × Fin d) ℂ (X → ℂ)} {T : Op X}
    {s : Finset ℕ} {P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)}
    {C C' : Op Y} {D D' : (Bool → Op X) → Op Y}
    {U : (X → ℂ) → Act X} {A L K r ε : ℝ}

def price (X : Type) [Fintype X] (A L K r : ℝ) : ℝ :=
  Fintype.card X * A * (1 + r + L*r + K*r)

theorem choose (M : ℝ) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ d → M * δ ≤ ε := by
  refine ⟨ε/(1+|M|),by positivity,fun δ h hd => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hd
  exact (mul_le_mul_of_nonneg_right (le_abs_self M) h).trans (by linarith)

theorem Lift.estimate (h : Lift b T B s P C C' D D' δ)
    {G : (Y → ℂ) →ₗ[ℂ] W} (test : Tests G s P C C' D D')
    (F : Bool → (Y → ℂ) → X → ℂ) (hl : 0 ≤ L)
    (hf : ∀ k x y, ‖F k x - F k y‖ ≤ L * ‖G (x-y)‖)
    (ha : 0 ≤ A) (hu : TinyVector U A) (wu : ∀ x, Window b T B (U x))
    (ψ : (Y → ℂ) → ℝ) (hk : 0 ≤ K) (hr : 0 ≤ r)
    (bound : ∀ x, ‖ψ x‖ ≤ 1)
    (lip : ∀ x y, ‖ψ x - ψ y‖ ≤ K * ‖G (x-y)‖)
    (supp : ∀ x, ψ x ≠ 0 → ‖G x‖ ≤ r)
    (cost : price X A L K r * δ ≤ ε) :
    Small G (fun x => field s P C F ψ U x x - (ψ x : ℂ) • D (raw (ends F U x)) x) ε := by
  have hd := h.pos
  let M := Fintype.card X * A * δ
  have hm : 0 ≤ M := by unfold M; positivity
  let R := fun x => remOp s P C D (ends F U x)
  have eq : (fun x => field s P C F ψ U x x - (ψ x : ℂ) • D (raw (ends F U x)) x) =
      gated ψ R := by
    funext x
    unfold gated R remOp
    rw [LinearMap.sub_apply,smul_sub]
    rfl
  rw [eq]
  obtain ⟨a,l⟩ := h.measured test F hl hf ha hu wu
  obtain ⟨v,w⟩ := gated_error G ψ R hm (mul_nonneg hm hl) hk hr a l bound lip supp
  have pay : M+M*r+M*L*r+K*M*r ≤ ε := by
    apply le_trans _ cost
    exact le_of_eq (by unfold M price; ring)
  refine ⟨fun x => (v x).trans ?_,fun x y => (w x y).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  · linarith only [pay,hm,mul_nonneg (mul_nonneg hm hl) hr,mul_nonneg (mul_nonneg hk hm) hr]
  linarith only [pay,mul_nonneg hm hr]

omit [DecidableEq X] in
theorem tests_physical (G : (Y → ℂ) →ₗ[ℂ] W)
    (good : ∀ (R : Op Y) (M : ℝ), 0 ≤ M → Good R M → ∀ v, ‖G (R v)‖ ≤ M * ‖G v‖) :
    Tests G s P C C' D D' := fun _ _ M hm h _ => good _ M hm h

omit [DecidableEq X] [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem commute_sum (H : Op Y) (h : ∀ v, H (C v) = C' (H v)) (a : ℕ → ℂ)
    (s : Finset ℕ) (v : Y → ℂ) :
    H ((∑ j ∈ s, a j • C^j) v) = (∑ j ∈ s, a j • C'^j) (H v) := by
  have e (j : ℕ) : H ((C^j) v) = (C'^j) (H v) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',pow_succ' C',Module.End.mul_apply,Module.End.mul_apply,h,ih]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,e]

omit [DecidableEq X] in
theorem tests_chart (H : Op Y) (h : ∀ v, H (C v) = C' (H v))
    (hd : ∀ f v, H (D f v) = D' f (H v))
    (G : (Y → ℂ) →ₗ[ℂ] W)
    (good : ∀ (R : Op Y) (M : ℝ), 0 ≤ M → Good R M → ∀ v, ‖G (R v)‖ ≤ M * ‖G v‖) :
    Tests (G.comp H) s P C C' D D' := by
  have e (f : Bool → Act X) (v : Y → ℂ) :
      H (remOp s P C D f v) = remOp s P C' D' f (H v) := by
    change H (((∑ j ∈ s, P (raw f) j • C^j) - D (raw f)) v) =
      ((∑ j ∈ s, P (raw f) j • C'^j) - D' (raw f)) (H v)
    rw [LinearMap.sub_apply,LinearMap.sub_apply,map_sub,commute_sum H h,hd]
  intro f g M hm _ r v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.sub_apply,map_sub,e,e]
  exact good _ M hm r (H v)

#print axioms choose
#print axioms Lift.estimate
#print axioms tests_physical
#print axioms commute_sum
#print axioms tests_chart
#check @Lift.estimate
end OrbitRows.Splice.Geo.Carry
