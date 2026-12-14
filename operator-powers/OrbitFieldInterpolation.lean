import OrbitFieldPivot

set_option autoImplicit false
noncomputable section
namespace OrbitField
variable {E R : Type*} [PseudoMetricSpace E] [NormedCommRing R] [NormedAlgebra ℝ R]
    {s : R} {Z : E → R} {w : ℕ → E → R} {k N B : ℕ}

def Approximates (s : R) (B N : ℕ) (Z D : E → R) (ε : ℝ) : Prop :=
  ∃ P : E → R, Regular P ∧ (∀ x, D x = 0 → P x = 0) ∧
    Tiny (fun x => s^N * D x - (s^B * P x) * Z x) ε

theorem pivot_step (h : Ladder s Z w k) {j : ℕ} (hj : j ≤ k)
    (hn : B + 2*j ≤ N) (D : E → R) (hd : Regular D)
    {τ ε : ℝ} (ht : 0 < τ) (he : 0 < ε)
    (sep : ∀ x, D x ≠ 0 → τ ≤ ‖w (j+1) x‖)
    (lower : ∀ (D' : E → R), Regular D' → ∀ r : ℝ, 0 < r →
      (∀ x, D' x ≠ 0 → r ≤ ‖w j x‖) → Approximates s B N Z D' (ε/2)) :
    Approximates s B N Z D ε := by
  obtain ⟨u,g,hu,hg,split,inv⟩ := h.pivot j hj τ ht
  let v := fun x => s^j * u x
  let F := fun x => s^(N-(B+2*j)) * D x * (g x)^2
  let H := fun x => s^N * D x
  let L := fun x => s^B * F x
  have hv : Regular v := (const _).mul hu
  have hF : Regular F := ((const _).mul hd).mul (hg.pow 2)
  have hL : Regular L := (const _).mul hF
  have hw := h.prefixLip j hj
  obtain ⟨A,ha,a⟩ := hL
  obtain ⟨W,hw₀,b⟩ := hw
  have lift (x : E) (hx : ‖w j x‖ ≤ 2*(τ/4)) : L x * v x ^ 2 = H x :=
    factor hn (D x) (g x) (u x) (fun e => inv x (sep x e) (by linarith))
  obtain ⟨r,hr,_,_,step⟩ := reduce_step L v (w j) H ha ha hw₀
    a.1 a.2 b.2 (show 0 < τ/4 by positivity) he lift
  have rwj : Regular (w j) := h.prefixLip j hj
  obtain ⟨Q,hQ,hzero,err⟩ := lower (rest r D (w j)) (hd.sub (rwj.cut_mul hd hr)) r hr
    (fun x hx => (lowering hr D (w j) x hx).2.le)
  refine ⟨fun x => patch r F v (w j) x + Q x,
    (rwj.cut_mul (hF.mul (hv.sub rwj)) hr).add hQ,?_,?_⟩
  · intro x hx
    have hh : rest r D (w j) x = 0 := by rw [rest,hx,smul_zero,sub_zero]
    simp [patch,F,hx,hzero x hh]
  have eq : ∀ x, w j x + v x = Z x := fun x => (split x).symm
  have localErr : Tiny (fun x => rest r H (w j) x - (s^B * Q x) * (w j x + v x)) (ε/2) := by
    simp only [H,rest_factor,eq]
    exact err
  have result := step (fun x => s^B * Q x) localErr
  simp only [L,H,patch_factor,eq,← mul_add] at result
  exact result

/-- The multiplier has the prescribed order and vanishes wherever D
vanishes. The induction preserves one bound for both norms of the error. -/
theorem interpolate (h : Ladder s Z w k) (hn : B + 2*k ≤ N)
    (D : E → R) (hd : Regular D) {τ ε : ℝ} (ht : 0 < τ) (he : 0 < ε)
    (sep : ∀ x, D x ≠ 0 → τ ≤ ‖w (k+1) x‖) :
    Approximates s B N Z D ε := by
  suffices ∀ j ≤ k, ∀ (D' : E → R), Regular D' → ∀ t e : ℝ, 0 < t → 0 < e →
      (∀ x, D' x ≠ 0 → t ≤ ‖w (j+1) x‖) → Approximates s B N Z D' e from
    this k le_rfl D hd τ ε ht he sep
  intro j
  induction j with
  | zero =>
    intro hj D' hd' t e ht' he' hs
    apply pivot_step h hj (by omega) D' hd' ht' he' hs
    intro A _ r hr ha
    have zero (x : E) : A x = 0 := by
      by_contra hx
      have bad := ha x hx
      rw [h.zero,norm_zero] at bad
      exact not_le.mpr hr bad
    refine ⟨fun _ => 0,const _,fun _ _ => rfl,?_,?_⟩
    · intro x
      simpa [zero] using (half_pos he').le
    intro x y
    simpa [zero] using mul_nonneg (half_pos he').le (dist_nonneg (x := x) (y := y))
  | succ j ih =>
    intro hj D' hd' t e ht' he' hs
    apply pivot_step h hj (by omega) D' hd' ht' he' hs
    exact fun A hA r hr hr' => ih (by omega) A hA r (e/2) hr (half_pos he') hr'

#print axioms pivot_step
#print axioms interpolate
#check @interpolate
end OrbitField
