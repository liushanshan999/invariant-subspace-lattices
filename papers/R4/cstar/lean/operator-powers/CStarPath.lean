import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The analytic limit argument for quasinilpotent lifting. The fixed-order
lifting and relative endpoint results are inputs. No uniform order at the
limiting endpoint is required. -/

set_option autoImplicit false
noncomputable section
namespace CStarPath
open Filter Topology Set

variable {A B X : Type*} [NormedRing A] [NormedRing B]

/-- A bound for a fixed power along the entire parameter set is inherited
by `a`. This formulation avoids choosing maxima or assuming their decay. -/
def Controlled (p : X → B) (s : Set X) (a : A) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ c : ℝ, (∀ t ∈ s, ‖p t ^ k‖ ≤ c) → ‖a ^ k‖ ≤ c

theorem controlled_limit {p : X → B} {s : Set X} {u : ℕ → A} {a : A}
    (hu : Tendsto u atTop (𝓝 a)) (hc : ∀ j, Controlled p s (u j)) :
    Controlled p s a := by
  intro k hk c h
  exact le_of_tendsto' (hu.pow k).norm fun j => hc j k hk c h

section Spectrum
variable [NormedAlgebra ℂ B] [CompleteSpace B]

/-- Extract a positive exponent from the spectral radius formula. -/
theorem small_power (b : B) (hb : spectralRadius ℂ b = 0) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ ‖b ^ n‖ < r ^ n := by
  have h := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius b
  rw [hb] at h
  obtain ⟨n, hn, hlt⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hr)))).exists
  have hroot := (ENNReal.ofReal_lt_ofReal_iff hr).mp hlt
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpow := pow_lt_pow_left₀ hroot (Real.rpow_nonneg (norm_nonneg _) _) hn.ne'
  rw [← Real.rpow_mul_natCast (norm_nonneg _), one_div, inv_mul_cancel₀ hn',
    Real.rpow_one] at hpow
  exact ⟨n, hn, hpow⟩

/-- Compactness promotes the pointwise estimates to a *single* exponent,
even when there is no uniform nilpotency order on the compact set. -/
theorem uniform_power [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {p : X → B} (hp : ContinuousOn p s) (hq : ∀ x ∈ s, spectralRadius ℂ (p x) = 0)
    {r : ℝ} (hr : 0 < r) : ∃ n : ℕ, 0 < n ∧ ∀ x ∈ s, ‖p x ^ n‖ ≤ r ^ n := by
  classical
  choose n hn hsmall using fun x (hx : x ∈ s) => small_power (p x) (hq x hx) hr
  let U := fun x (hx : x ∈ s) => {y | ‖p y ^ n x hx‖ < r ^ n x hx}
  have hU : ∀ x (hx : x ∈ s), U x hx ∈ 𝓝[s] x :=
    fun x hx => ((hp x hx).pow (n x hx)).norm.eventually (gt_mem_nhds (hsmall x hx))
  obtain ⟨t, ht⟩ := hs.elim_nhdsWithin_subcover' U hU
  let m : s → ℕ := fun x => n x x.2
  let N := ∏ x ∈ t, m x
  have hN : 0 < N := Finset.prod_pos fun x _ => hn x x.2
  refine ⟨N, hN, fun y hy => ?_⟩
  obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (ht hy)
  have hxy : ‖p y ^ m x‖ ≤ r ^ m x := le_of_lt hyx
  obtain ⟨q, hq'⟩ : m x ∣ N := Finset.dvd_prod_of_mem m hx
  have hqpos : 0 < q := Nat.pos_of_ne_zero fun he => by simp [hq', he] at hN
  rw [hq', pow_mul, pow_mul]
  exact (norm_pow_le' _ hqpos).trans (pow_le_pow_left₀ (norm_nonneg _) hxy q)

variable [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

/-- One common small power for each tolerance suffices to exclude every
nonzero spectral value of the limit. -/
theorem controlled_quasinilpotent [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {p : X → B} (hp : ContinuousOn p s) (hq : ∀ x ∈ s, spectralRadius ℂ (p x) = 0)
    {a : A} (hc : Controlled p s a) : spectralRadius ℂ a = 0 := by
  apply le_antisymm _ (zero_le _)
  apply iSup₂_le
  intro z hz
  suffices z = 0 by simp [this]
  by_contra hne
  have hzpos := norm_pos_iff.mpr hne
  obtain ⟨n, hn, hsmall⟩ := uniform_power hs hp hq (half_pos hzpos)
  have h := (spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow a n hz)).trans
    (hc n hn _ hsmall)
  rw [norm_pow] at h
  exact (pow_lt_pow_left₀ (half_lt_self hzpos) (half_pos hzpos).le hn.ne').not_ge h

end Spectrum

/-- The nilpotency order need only be locally bounded off zero. -/
def LocalOrders (p : ℝ → B) : Prop :=
  ∀ x ∈ Ioc (0 : ℝ) 1, ∃ d : ℕ, ∀ᶠ t in 𝓝[Ioc (0 : ℝ) 1] x, p t ^ d = 0

theorem segment_order {p : ℝ → B} (hp : LocalOrders p)
    {v u : ℝ} (hv : 0 < v) (hu : u ≤ 1) :
    ∃ d : ℕ, 0 < d ∧ ∀ t ∈ Icc v u, p t ^ d = 0 := by
  classical
  have hsub : Icc v u ⊆ Ioc (0 : ℝ) 1 :=
    fun _ ht => ⟨hv.trans_le ht.1, ht.2.trans hu⟩
  choose n hn using fun x (hx : x ∈ Icc v u) => hp x (hsub hx)
  let U := fun x (hx : x ∈ Icc v u) => {t | p t ^ n x hx = 0}
  have hU : ∀ x (hx : x ∈ Icc v u), U x hx ∈ 𝓝[Icc v u] x :=
    fun x hx => (hn x hx).filter_mono (nhdsWithin_mono x hsub)
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_nhdsWithin_subcover' U hU
  let m : Icc v u → ℕ := fun x => n x x.2
  refine ⟨s.sup m + 1, Nat.succ_pos _, fun t ht => ?_⟩
  obtain ⟨x, hx, htx⟩ := Set.mem_iUnion₂.mp (hs ht)
  exact pow_eq_zero_of_le ((Finset.le_sup (f := m) hx).trans (Nat.le_succ _)) htx

/-- An adaptive mesh makes the errors summable for any continuous path;
no Lipschitz estimate or prescribed rate at the endpoint is needed. -/
theorem adaptive_mesh {p : ℝ → B} (hp : ContinuousOn p (Icc 0 1)) :
    ∃ s : ℕ → ℝ, (∀ n, 0 < s n ∧ s n ≤ 1) ∧ (∀ n, s (n+1) ≤ s n) ∧
      ∀ n, ∀ t ∈ Icc 0 (s n), dist (p t) (p 0) ≤ (1/2 : ℝ)^n := by
  have h0 := Metric.continuousWithinAt_iff.mp (hp 0 (left_mem_Icc.mpr zero_le_one))
  choose d hd hclose using fun n : ℕ => h0 ((1/2 : ℝ)^n) (by positivity)
  let s : ℕ → ℝ := Nat.rec (min 1 (d 0 / 2)) (fun n u => min u (d (n+1) / 2))
  have sb (n : ℕ) : 0 < s n ∧ s n ≤ 1 ∧ s n < d n := by
    induction n with
    | zero =>
      exact ⟨lt_min zero_lt_one (half_pos (hd 0)), min_le_left _ _,
        (min_le_right _ _).trans_lt (half_lt_self (hd 0))⟩
    | succ n ih =>
      exact ⟨lt_min ih.1 (half_pos (hd _)), (min_le_left _ _).trans ih.2.1,
        (min_le_right _ _).trans_lt (half_lt_self (hd _))⟩
  refine ⟨s, fun n => ⟨(sb n).1, (sb n).2.1⟩, fun _ => min_le_left _ _,
    fun n t ht => (hclose n ⟨ht.1, ht.2.trans (sb n).2.1⟩ ?_).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact ht.2.trans_lt (sb n).2.2

/-- The fixed-order lifting theorem is used only for one initial value. -/
def FixedLift (π : A → B) : Prop :=
  ∀ b : B, ∀ d : ℕ, 0 < d → b ^ d = 0 →
    ∃ a : A, π a = b ∧ a ^ d = 0 ∧ ∀ k : ℕ, 0 < k → ‖a ^ k‖ ≤ ‖b ^ k‖

/-- Endpoint estimate (6), restricted to backwards subintervals of `p`.
Arbitrary common upper bounds replace the maximum of the two suprema. -/
def Endpoint (π : A → B) (p : ℝ → B) : Prop :=
  ∀ u v : ℝ, 0 < v → v ≤ u → u ≤ 1 →
    ∀ d : ℕ, 0 < d → (∀ t ∈ Icc v u, p t ^ d = 0) →
      ∀ a : A, π a = p u → a ^ d = 0 →
        ∀ δ η : ℝ, (∀ t ∈ Icc v u, dist (p t) (p u) ≤ δ) → 0 < η →
          ∃ a' : A, π a' = p v ∧ a' ^ d = 0 ∧ dist a' a ≤ δ + η ∧
            ∀ k : ℕ, 0 < k → ∀ c : ℝ, ‖a ^ k‖ ≤ c →
              (∀ t ∈ Icc v u, ‖p t ^ k‖ ≤ c) → ‖a' ^ k‖ ≤ c

/-- Dependent selection records both the invariant at each step and the
distance estimate between consecutive choices. -/
theorem geometric_selection [CompleteSpace A] (P : ℕ → A → Prop) (c : ℝ)
    (initial : ∃ a, P 0 a)
    (step : ∀ n a, P n a → ∃ b, P (n+1) b ∧ dist b a ≤ c * (1/2 : ℝ)^n) :
    ∃ u : ℕ → A, (∀ n, P n (u n)) ∧ ∃ a, Tendsto u atTop (𝓝 a) := by
  obtain ⟨x, hx⟩ := initial
  let S (n : ℕ) := {a : A // P n a}
  have advance (n : ℕ) (a : S n) :
      ∃ b : S (n+1), dist b.val a.val ≤ c * (1/2 : ℝ)^n := by
    obtain ⟨b, hb, hdist⟩ := step n a.val a.property
    exact ⟨⟨b, hb⟩, hdist⟩
  choose f hf using advance
  let u : (n : ℕ) → S n := Nat.rec (motive := S) ⟨x, hx⟩ f
  refine ⟨fun n => (u n).val, fun n => (u n).property,
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) c (by norm_num) ?_)⟩
  intro n
  rw [dist_comm]
  exact hf n (u n)

/-- The full geometric iteration, including the intersection of all power
constraints. The map need only be continuous for this part of the proof. -/
theorem path_limit [CompleteSpace A] {π : A → B} (hπ : Continuous π)
    {p : ℝ → B} (hp : ContinuousOn p (Icc 0 1)) (ho : LocalOrders p)
    (hf : FixedLift π) (he : Endpoint π p) :
    ∃ a : A, π a = p 0 ∧ Controlled p (Icc 0 1) a := by
  obtain ⟨s, hs, hdec, hclose⟩ := adaptive_mesh hp
  have hmem (n : ℕ) : s n ∈ Icc (0 : ℝ) 1 := ⟨(hs n).1.le, (hs n).2⟩
  let P := fun (n : ℕ) (a : A) =>
    π a = p (s n) ∧ IsNilpotent a ∧ Controlled p (Icc 0 1) a
  have initial : ∃ a, P 0 a := by
    obtain ⟨d, hd, hpd⟩ := segment_order ho (hs 0).1 (hs 0).2
    obtain ⟨a, ha, had, hpow⟩ := hf (p (s 0)) d hd (hpd _ ⟨le_rfl, le_rfl⟩)
    exact ⟨a, ha, ⟨d, had⟩, fun k hk c hc => (hpow k hk).trans (hc _ (hmem 0))⟩
  have step (n : ℕ) (a : A) (ha : P n a) :
      ∃ b, P (n+1) b ∧ dist b a ≤ 3 * (1/2 : ℝ)^n := by
    obtain ⟨hπa, ⟨m, hm⟩, hca⟩ := ha
    obtain ⟨d, hd, hpd⟩ := segment_order ho (hs (n+1)).1 (hs n).2
    let w := (1/2 : ℝ)^n
    have hseg (t : ℝ) (ht : t ∈ Icc (s (n+1)) (s n)) :
        dist (p t) (p (s n)) ≤ w + w :=
      (dist_triangle_right _ _ (p 0)).trans (add_le_add
        (hclose n t ⟨(hs (n+1)).1.le.trans ht.1, ht.2⟩)
        (hclose n _ ⟨(hs n).1.le, le_rfl⟩))
    obtain ⟨b, hπb, hbd, hdist, hb⟩ :=
      he _ _ (hs (n+1)).1 (hdec n) (hs n).2 (max d m) (hd.trans_le (le_max_left _ _))
        (fun t ht => pow_eq_zero_of_le (le_max_left _ _) (hpd t ht)) a hπa
        (pow_eq_zero_of_le (le_max_right _ _) hm) (w + w) w hseg (by unfold w; positivity)
    refine ⟨b, ⟨hπb, ⟨_, hbd⟩, ?_⟩, hdist.trans ?_⟩
    · intro k hk c hc
      exact hb k hk c (hca k hk c hc)
        fun t ht => hc t (Icc_subset_Icc (hs (n+1)).1.le (hs n).2 ht)
    · change w + w + w ≤ 3 * w
      linarith
  obtain ⟨u, hu, a, ha⟩ := geometric_selection P 3 initial step
  refine ⟨a, tendsto_nhds_unique ((hπ.tendsto a).comp ha) ?_,
    controlled_limit ha (fun n => (hu n).2.2)⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num))
  intro n
  rw [Function.comp_apply, (hu n).1]
  exact hclose n _ ⟨(hs n).1.le, le_rfl⟩

variable [NormedAlgebra ℂ B]

/-- The only spectral assumption on the path is at its limiting endpoint. -/
theorem path_radius {p : ℝ → B} (ho : LocalOrders p) (h0 : spectralRadius ℂ (p 0) = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, spectralRadius ℂ (p t) = 0 := by
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · rwa [← h]
  obtain ⟨d, hd, hpd⟩ := segment_order ho h ht.2
  have hz : p t ^ d = 0 := hpd t ⟨le_rfl, le_rfl⟩
  have hle := spectrum.spectralRadius_pow_le (𝕜 := ℂ) (p t) d hd.ne'
  rw [hz, spectrum.spectralRadius_zero] at hle
  by_contra hne
  exact pow_ne_zero d hne (le_antisymm hle (zero_le _))

variable [CompleteSpace B] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

/-- Quasinilpotent lifting from a locally bounded-order path and the two
fixed-order lifting inputs. The result retains every common power bound. -/
theorem path_lift {π : A → B} (hπ : Continuous π)
    {p : ℝ → B} (hp : ContinuousOn p (Icc 0 1)) (ho : LocalOrders p)
    (h0 : spectralRadius ℂ (p 0) = 0) (hf : FixedLift π) (he : Endpoint π p) :
    ∃ a : A, π a = p 0 ∧ spectralRadius ℂ a = 0 ∧ Controlled p (Icc 0 1) a := by
  obtain ⟨a, ha, hc⟩ := path_limit hπ hp ho hf he
  exact ⟨a, ha, controlled_quasinilpotent isCompact_Icc hp (path_radius ho h0) hc, hc⟩

/-- A single lift attains equality for *every* power whose norm is maximal
on the path at zero. In particular this includes the prescribed finite list
after normalization; the hypothesis is not automatic for every power. -/
theorem exact_powers (π : A →ₐ[ℂ] B) (hπ : ∀ a, ‖π a‖ ≤ ‖a‖)
    {p : ℝ → B} (hp : ContinuousOn p (Icc 0 1)) (ho : LocalOrders p)
    (h0 : spectralRadius ℂ (p 0) = 0) (hf : FixedLift π) (he : Endpoint π p) :
    ∃ a : A, π a = p 0 ∧ spectralRadius ℂ a = 0 ∧ Controlled p (Icc 0 1) a ∧
      ∀ k : ℕ, 0 < k → (∀ t ∈ Icc (0 : ℝ) 1, ‖p t ^ k‖ ≤ ‖p 0 ^ k‖) →
        ‖a ^ k‖ = ‖p 0 ^ k‖ := by
  have hcont : Continuous π := by
    have h : LipschitzWith 1 π := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm, map_sub] using hπ (a-b)
    exact h.continuous
  obtain ⟨a, ha, hr, hc⟩ := path_lift hcont hp ho h0 hf he
  refine ⟨a, ha, hr, hc, fun k hk hmax => le_antisymm (hc k hk _ hmax) ?_⟩
  simpa only [map_pow, ha] using hπ (a ^ k)

#print axioms controlled_limit
#print axioms small_power
#print axioms uniform_power
#print axioms controlled_quasinilpotent
#print axioms segment_order
#print axioms adaptive_mesh
#print axioms geometric_selection
#print axioms path_limit
#print axioms path_radius
#print axioms path_lift
#print axioms exact_powers
end CStarPath
