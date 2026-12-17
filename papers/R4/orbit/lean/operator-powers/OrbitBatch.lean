import OrbitDetect

set_option autoImplicit false
noncomputable section
namespace OrbitClosed
open Filter Topology OrbitLimit Finset
variable {P E : Type} [SemilatticeSup P] [OrderBot P] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The copied differences and the new target coordinates are controlled
as vector sums; the layer errors alone are charged in the sum of norms. -/
theorem sum_batch (f D H : ℕ → E) (u : ℕ → ℂ) (y : E) (n m : ℕ) (hn : n ≤ m)
    (start : f n = 0) (v : ℕ → ℝ) (d g w : ℝ)
    (step : ∀ j ∈ Ico n m,
      ‖f (j+1) - f j - (D j + H j + u j • y)‖ ≤ v j - v (j+1))
    (pos : 0 ≤ v m) (copy : ‖∑ j ∈ Ico n m, D j‖ ≤ d)
    (extra : ‖∑ j ∈ Ico n m, H j‖ ≤ g) (miss : ‖(∑ j ∈ Ico n m, u j) - 1‖ ≤ w) :
    ‖f m - y‖ ≤ v n + (d + g + w * ‖y‖) := by
  have herr := (norm_sum_le (Ico n m) (fun j => f (j+1) - f j -
    (D j + H j + u j • y))).trans (sum_le_sum step)
  have ht : ∑ j ∈ Ico n m, (v j - v (j+1)) = v n - v m := by
    rw [← neg_sub (v m) (v n), ← sum_Ico_sub v hn, ← sum_neg_distrib]
    simp only [neg_sub]
  rw [sum_sub_distrib, sum_Ico_sub f hn, start, sub_zero, sum_add_distrib, sum_add_distrib,
    ← sum_smul, ht] at herr
  let z := (∑ j ∈ Ico n m, D j) + (∑ j ∈ Ico n m, H j) + (∑ j ∈ Ico n m, u j) • y
  rw [← sub_add_sub_cancel (f m) z y]
  refine (norm_add_le _ _).trans (add_le_add (herr.trans (sub_le_self _ pos)) ?_)
  unfold z
  have scale (a : ℂ) : a • y - y = (a-1) • y := by rw [sub_smul, one_smul]
  rw [add_sub_assoc, scale]
  apply (norm_add_le _ _).trans
  rw [norm_smul]
  exact add_le_add ((norm_add_le _ _).trans (add_le_add copy extra))
    (mul_le_mul_of_nonneg_right miss (norm_nonneg _))

/-- A family of batches for a single target. The base layer may change
with the batch and a lift need exist only after that batch is complete. -/
structure Batches (s : Sections E) (x y : E) where
  n : ℕ → ℕ
  late : Tendsto n atTop atTop
  e : ℕ → ℝ
  B : ℕ → ℝ
  v : ℕ → ℝ
  d : ℕ → ℝ
  g : ℕ → ℝ
  w : ℕ → ℝ
  ez : Tendsto e atTop (𝓝 0)
  vz : Tendsto v atTop (𝓝 0)
  dz : Tendsto d atTop (𝓝 0)
  gz : Tendsto g atTop (𝓝 0)
  wz : Tendsto w atTop (𝓝 0)
  work : ∀ᶠ r in atTop, ∃ (f D H : ℕ → E) (u : ℕ → ℂ), f (n r) = 0 ∧
    (∀ j, n r ≤ j → ‖f (j+1) - f j - (D j + H j + u j • y)‖ ≤ v j - v (j+1)) ∧
    ∀ᶠ m in atTop, 0 ≤ v m ∧ ‖∑ j ∈ Ico (n r) m, D j‖ ≤ d r ∧
      ‖∑ j ∈ Ico (n r) m, H j‖ ≤ g r ∧ ‖(∑ j ∈ Ico (n r) m, u j) - 1‖ ≤ w r ∧
      ∃ l : Lift s m (e m) (B r), l.U (s.P m x) = f m

theorem Batches.bound {s : Sections E} {x y : E} (b : Batches s x y) :
    ∃ (e B D : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧ Tendsto D atTop (𝓝 0) ∧
      ∀ᶠ r in atTop, ∀ᶠ m in atTop, ∃ l : Lift s m (e m) (B r),
        ‖l.U (s.P m x) - y‖ ≤ D r := by
  refine ⟨b.e,b.B,fun r => b.v (b.n r) + (b.d r + b.g r + b.w r * ‖y‖), b.ez,?_,?_⟩
  · simpa only [Function.comp_def, zero_mul, add_zero] using
      (b.vz.comp b.late).add ((b.dz.add b.gz).add (b.wz.mul_const ‖y‖))
  filter_upwards [b.work] with r hr
  obtain ⟨f,D,H,u,h0,step,hm⟩ := hr
  filter_upwards [hm, eventually_ge_atTop (b.n r)] with m h hnm
  obtain ⟨hp,hd,hg,hw,l,hl⟩ := h
  refine ⟨l,?_⟩
  rw [hl]
  exact sum_batch f D H u y _ _ hnm h0 b.v _ _ _ (fun j hj => step j (mem_Ico.mp hj).1)
    hp hd hg hw

variable [CompleteSpace E]

def Charts.writes {c : Cuts P E} (a : Charts c) (s : Sections E) (color : P → Set E)
    (zero : ∀ y ∈ color ⊥, y = 0)
    (join : ∀ b i j, b ≤ i ⊔ j → color b ⊆
      closure (Submodule.span ℂ (color i ∪ color j) : Set E))
    (cover : ∀ n I, c.L n I ≤ Submodule.span ℂ {y | ∃ i, I.val i = true ∧ y ∈ color i})
    (preserves : ∀ n I, ∀ᶠ m in atTop, ∀ x ∈ c.L n I, s.S m x ∈ c.L m I)
    (make : ∀ i x, (∀ᶠ m in atTop, ∀ J : Idl P, J.val i ≠ true →
      4 * a.C m ≤ gap c a.G x m J) → ∀ y ∈ color i, Batches s x y) :
    Heads.Writes c.heads.toHeads s where
  color := color
  zero := zero
  join := join
  cover := cover
  preserves := preserves
  write := by
    intro I x hx
    obtain ⟨i,hi,z,hz⟩ := a.separate I x hx
    exact ⟨i, hi, fun y hy => ⟨z,(make i _ hz y hy).bound⟩⟩

#print axioms sum_batch
#print axioms Batches.bound
#check @Charts.writes
end OrbitClosed
