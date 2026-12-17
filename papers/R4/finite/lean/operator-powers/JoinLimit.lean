import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.DeriveFintype

set_option autoImplicit false

/- The classification step of finite-join.md, on the actual ambient Hilbert space.
   All input data to the analytic argument are explicit. -/
noncomputable section
namespace JoinLimit
open Filter Topology Submodule
open scoped InnerProductSpace
abbrev H := ℓ²(ℕ, ℂ)
abbrev Op := H →L[ℂ] H
abbrev Space := Submodule ℂ H

def Invariant {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (N : Submodule ℂ E) : Prop := ∀ x ∈ N, T x ∈ N

def Lat (T : Op) := {N : Space | IsClosed (N : Set H) ∧ Invariant T N}

theorem poly_invariant {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T U : (E →L[ℂ] E)} {N : (Submodule ℂ E)} (hN : Invariant T N)
    (h : U ∈ Algebra.adjoin ℂ ({T} : Set (E →L[ℂ] E))) : Invariant U N := by
  induction h using Algebra.adjoin_induction with
  | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; exact hN
  | algebraMap r =>
    intro x hx
    rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply]
    exact N.smul_mem _ hx
  | add _ _ _ _ hu hv => exact fun x hx => N.add_mem (hu x hx) (hv x hx)
  | mul _ _ _ _ hu hv => exact fun x hx => hu _ (hv _ hx)

private theorem avoid {ι : Type} (P : Space) (F : ι → Space) (s : Finset ι)
    (h : ∀ i ∈ s, ¬P ≤ F i) : ∃ x ∈ P, ∀ i ∈ s, x ∉ F i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, P.zero_mem, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨x, hx, hx'⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have ha := h a (Finset.mem_insert_self _ _)
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ P, y ∉ F a := by
      by_contra! hn
      exact ha (fun _ hmem => hn _ hmem)
    let bad (i : ι) := {t : ℂ | x + t • y ∈ F i}
    have hf : ∀ i ∈ insert a s, (bad i).Finite := by
      intro i hi
      apply Set.Subsingleton.finite
      intro r hr t ht
      by_contra hrt
      have hd : (r - t) • y ∈ F i := by
        rw [sub_smul]
        simpa only [add_sub_add_left_eq_sub] using
          (F i).sub_mem (show x + r • y ∈ F i from hr) (show x + t • y ∈ F i from ht)
      have hm : y ∈ F i := by
        simpa only [inv_smul_smul₀ (sub_ne_zero.mpr hrt)] using
          (F i).smul_mem (r - t)⁻¹ hd
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hy' hm
      · exact hx' i hi (by simpa using (F i).sub_mem hr ((F i).smul_mem r hm))
    obtain ⟨t, ht⟩ := ((insert a s).finite_toSet.biUnion hf).exists_notMem
    exact ⟨_, P.add_mem hx (P.smul_mem t hy), fun i hi hmem =>
      ht (Set.mem_biUnion hi (show t ∈ bad i from hmem))⟩

theorem common_detector {ι : Type} [Finite ι] {N : Space} (hc : IsClosed (N : Set H))
    (M : ι → Space) (h : ∀ i, ¬ M i ≤ N) : ∃ w ∈ Nᗮ, ∀ i, w ∉ (M i)ᗮ := by
  letI := Fintype.ofFinite ι
  obtain ⟨w, hw, test⟩ := avoid Nᗮ (fun i => (M i)ᗮ) Finset.univ (by
    intro i _ hle
    apply h i
    have hm := (M i).le_orthogonal_orthogonal.trans (orthogonal_le hle)
    rw [orthogonal_orthogonal_eq_closure] at hm
    exact hm.trans (N.topologicalClosure_minimal le_rfl hc))
  exact ⟨w, hw, fun i => test i (Finset.mem_univ _)⟩

def mass (x y : H) : ℝ := ‖x‖ ^ 2 + ‖y‖ ^ 2
def score {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) (x y : E) : ℝ := (⟪A x, y⟫_ℂ).re

def Certified (T : Op) (ε : ℝ) (A : Op) : Prop :=
  ∃ Q ∈ Algebra.adjoin ℂ ({T} : Set Op), ‖Q - A‖ ≤ ε

structure Frame where
  K : ℕ → Space
  inc : Monotone K
  dense : ∀ x : H, ∃ u : ℕ → H, (∀ n, u n ∈ K n) ∧ Tendsto u atTop (𝓝 x)
  W : ℕ → Set Op
  zero : ∀ n, 0 ∈ W n
  unit : ∀ n, ∀ A ∈ W n, ‖A‖ ≤ 1
  left : ℕ → Op
  right : ℕ → Op
  slots : ∀ n, ∀ x ∈ K (n+1), left n x ∈ K n ∧ right n x ∈ K n ∧
    ‖left n x‖ ^ 2 + ‖right n x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2
  fix : ∀ n, ∀ x ∈ K n, left n x = x ∧ right n x = x
  rem : ℕ → ℝ
  pos : ∀ n, 0 ≤ rem n
  dec : Antitone rem
  tol : ℕ → ℝ
  tends : Tendsto tol atTop (𝓝 0)

structure Tower (T : Op) extends Frame where
  split : ∀ n, ∀ A ∈ W n, ∀ B ∈ W n, ∃ C ∈ W (n+1), Certified T (tol (n+1)) C ∧
    ∀ x ∈ K (n+1), ∀ y ∈ K (n+1),
      (score A (left n x) (left n y) + score B (right n x) (right n y)) / 2 ≤
        score C x y + (rem n - rem (n+1)) * mass x y

namespace Tower
variable {T : Op} (t : Tower T)

/-- A local test pays a fixed price per squared displacement. -/
structure Seed (v w : H) where
  k : ℕ
  p : H
  q : H
  hp : p ∈ t.K k
  hq : q ∈ t.K k
  μ : ℝ
  cost : ℝ
  nonneg : 0 ≤ cost
  margin : cost * mass (v-p) (w-q) + t.rem k * mass v w < μ
  test : ∀ x ∈ t.K k, ∀ y ∈ t.K k, ∃ A ∈ t.W k,
    μ ≤ score A x y + cost * mass (x-p) (y-q)

private theorem energy {n : ℕ} {x y : H} (hx : x ∈ t.K (n+1)) (hy : y ∈ t.K (n+1)) :
    mass (t.left n x) (t.left n y) + mass (t.right n x) (t.right n y) ≤ 2 * mass x y := by
  unfold mass
  linarith only [(t.slots n x hx).2.2, (t.slots n y hy).2.2]

private theorem shifted {n : ℕ} {x y p q : H} (hx : x ∈ t.K (n+1)) (hy : y ∈ t.K (n+1))
    (hp : p ∈ t.K n) (hq : q ∈ t.K n) :
    mass (t.left n x-p) (t.left n y-q) + mass (t.right n x-p) (t.right n y-q) ≤
      2 * mass (x-p) (y-q) := by
  have hi := t.inc (Nat.le_succ n)
  have e := t.energy ((t.K (n+1)).sub_mem hx (hi hp)) ((t.K (n+1)).sub_mem hy (hi hq))
  simpa only [map_sub, (t.fix n p hp).1, (t.fix n p hp).2, (t.fix n q hq).1,
    (t.fix n q hq).2] using e

theorem propagate {v w : H} (s : t.Seed v w) {n : ℕ} (hn : s.k ≤ n) :
    ∀ x ∈ t.K n, ∀ y ∈ t.K n, ∃ A ∈ t.W n,
      (s.k < n → Certified T (t.tol n) A) ∧
      s.μ ≤ score A x y + s.cost * mass (x-s.p) (y-s.q) + (t.rem s.k - t.rem n) * mass x y := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro x hx y hy
    obtain ⟨A, ha, h⟩ := s.test x hx y hy
    exact ⟨A, ha, fun hlt => False.elim (lt_irrefl _ hlt), by simpa using h⟩
  | succ n hn ih =>
    intro x hx y hy
    obtain ⟨hlx, hrx, _⟩ := t.slots n x hx
    obtain ⟨hly, hry, _⟩ := t.slots n y hy
    obtain ⟨A, ha, _, hA⟩ := ih _ hlx _ hly
    obtain ⟨B, hb, _, hB⟩ := ih _ hrx _ hry
    obtain ⟨C, hc, hcert, hC⟩ := t.split n A ha B hb
    refine ⟨C, hc, fun _ => hcert, ?_⟩
    have e := mul_le_mul_of_nonneg_left (t.energy hx hy) (sub_nonneg.mpr (t.dec hn))
    have d := mul_le_mul_of_nonneg_left
      (t.shifted hx hy (t.inc hn s.hp) (t.inc hn s.hq)) s.nonneg
    linarith only [hA, hB, hC x hx y hy, e, d]

theorem score_le (A : Op) (x y : H) : score A x y ≤ ‖A‖ * ‖x‖ * ‖y‖ := by
  exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg y))))

private theorem drift {N : Space} (hN : Invariant T N) {v w : H} (hv : v ∈ N) (hw : w ∈ Nᗮ)
    {A : Op} (ha : ‖A‖ ≤ 1) {ε : ℝ} (h : Certified T ε A) (x y : H) :
    score A x y ≤ ‖x-v‖ * ‖y‖ + ‖v‖ * ‖y-w‖ + ε * ‖v‖ * ‖w‖ := by
  obtain ⟨Q, hQ, e⟩ := h
  have hq : score Q v w = 0 := by
    unfold score
    rw [inner_right_of_mem_orthogonal (poly_invariant hN hQ v hv) hw, Complex.zero_re]
  have h1 := (score_le A (x-v) y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) (norm_nonneg _))
  have h2 := (score_le A v (y-w)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) (norm_nonneg _))
  rw [norm_sub_rev] at e
  have h3 := (score_le (A-Q) v w).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right e (norm_nonneg _)) (norm_nonneg _))
  unfold score at *
  simp only [map_sub, ContinuousLinearMap.sub_apply, inner_sub_left, inner_sub_right,
    Complex.sub_re, one_mul] at h1 h2 h3
  linarith only [h1,h2,h3,hq]

/-- A single strictly positive seed rules out every closed invariant cut
    having the specified pair in its two opposite sides. -/
theorem exclude {v w : H} (s : t.Seed v w) {N : Space} (hN : Invariant T N)
    (hv : v ∈ N) (hw : w ∈ Nᗮ) : False := by
  obtain ⟨x, hx, xv⟩ := t.dense v
  obtain ⟨y, hy, yw⟩ := t.dense w
  have lim : Tendsto (fun n => ‖x n-v‖ * ‖y n‖ + ‖v‖ * ‖y n-w‖ + t.tol n * ‖v‖ * ‖w‖ +
      s.cost * mass (x n-s.p) (y n-s.q) + t.rem s.k * mass (x n) (y n)) atTop
      (𝓝 (s.cost * mass (v-s.p) (w-s.q) + t.rem s.k * mass v w)) := by
    have h0 := ((xv.sub (tendsto_const_nhds (x := v))).norm.mul yw.norm).add
      ((yw.sub (tendsto_const_nhds (x := w))).norm.const_mul ‖v‖)
    have h1 := h0.add ((t.tends.mul_const ‖v‖).mul_const ‖w‖)
    have h2 := h1.add ((((xv.sub_const s.p).norm.pow 2).add
      ((yw.sub_const s.q).norm.pow 2)).const_mul s.cost)
    simpa only [mass, sub_self, norm_zero, zero_mul, mul_zero, add_zero, zero_add] using
      h2.add (((xv.norm.pow 2).add (yw.norm.pow 2)).const_mul (t.rem s.k))
  apply (not_le.mpr s.margin)
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop s.k] with n hn
  obtain ⟨A, ha, cert, bound⟩ := t.propagate s hn.le _ (hx n) _ (hy n)
  have e := drift hN hv hw (t.unit n A ha) (cert hn) (x n) (y n)
  have m : 0 ≤ mass (x n) (y n) := by unfold mass; positivity
  linarith only [e, bound, mul_nonneg (t.pos n) m]

end Tower

/-- Only the displayed binary join property is used; meets are not assumed. -/
structure Diagram (L : Type) [SemilatticeSup L] [OrderBot L] (T : Op) where
  M : L → Space
  member : ∀ a, M a ∈ Lat T
  bot : M ⊥ = ⊥
  order : ∀ a b, M a ≤ M b ↔ a ≤ b
  join : ∀ a b, M (a ⊔ b) ≤ (M a ⊔ M b).topologicalClosure

variable {L : Type} [SemilatticeSup L] [OrderBot L] [Finite L] {T : Op}

def Detects (d : Diagram L T) (t : Tower T) : Prop :=
  ∀ a v w, v ∉ d.M a → (∀ i, ¬ i ≤ a → w ∉ (d.M i)ᗮ) → Nonempty (t.Seed v w)

theorem classify (d : Diagram L T) (t : Tower T) (detect : Detects d t)
    (N : Space) (hn : N ∈ Lat T) : ∃ a, d.M a = N := by
  have hb : d.M ⊥ ≤ N := by rw [d.bot]; exact bot_le
  obtain ⟨a, ha, hmax⟩ := (Set.toFinite {b | d.M b ≤ N}).exists_maximal ⟨⊥, hb⟩
  change d.M a ≤ N at ha
  have miss : ∀ i, ¬ i ≤ a → ¬ d.M i ≤ N := by
    intro i hi h
    have hj := (d.join a i).trans ((d.M a ⊔ d.M i).topologicalClosure_minimal (sup_le ha h) hn.1)
    exact hi (le_sup_right.trans (hmax hj le_sup_left))
  obtain ⟨w, hw, good⟩ := common_detector hn.1 (fun i : {i // ¬ i ≤ a} => d.M i.val)
    (fun i => miss i.val i.property)
  refine ⟨a, le_antisymm ha ?_⟩
  intro v hv
  by_contra hv'
  obtain ⟨s⟩ := detect a v w hv' (fun i hi => good ⟨i, hi⟩)
  exact t.exclude s hn.2 hv hw

/-- Exact order isomorphism with *all* closed invariant spaces of T. -/
theorem exact_lattice (d : Diagram L T) (t : Tower T) (detect : Detects d t) :
    ∃ e : L ≃o ↥(Lat T), ∀ i, (e i).val = d.M i := by
  let f : L → ↥(Lat T) := fun i => ⟨d.M i, d.member i⟩
  have inj : Function.Injective f := by
    intro i j eq
    exact le_antisymm ((d.order _ _).mp (congrArg Subtype.val eq).le)
      ((d.order _ _).mp (congrArg Subtype.val eq).ge)
  have surj : Function.Surjective f := by
    intro N
    obtain ⟨i, h⟩ := classify d t detect N.val N.property
    exact ⟨i, Subtype.ext h⟩
  exact ⟨⟨Equiv.ofBijective f ⟨inj, surj⟩, fun {i j} => d.order i j⟩, fun _ => rfl⟩

inductive Diamond
  | low | a | b | c | high
  deriving DecidableEq, Fintype

namespace Diamond

def below (i j : Diamond) := i = low ∨ j = high ∨ i = j
instance (i j : Diamond) : Decidable (below i j) := by unfold below; infer_instance
def join (i j : Diamond) := if below i j then j else if below j i then i else high

instance : SemilatticeSup Diamond where
  le := below
  le_refl := fun _ => Or.inr (Or.inr rfl)
  le_trans := by decide
  le_antisymm := by decide
  sup := join
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide

instance : OrderBot Diamond where
  bot := low
  bot_le := fun _ => Or.inl rfl

def Middle (i : Diamond) := i ≠ low ∧ i ≠ high

end Diamond

open Diamond

private theorem actual_top (d : Diagram Diamond T) (t : Tower T) (detect : Detects d t) :
    d.M high = ⊤ := by
  obtain ⟨i, hi⟩ := classify d t detect ⊤
    ⟨by simp, fun _ _ => Submodule.mem_top⟩
  exact top_unique (hi ▸ (d.order i high).mpr (Or.inr (Or.inl rfl)) : (⊤ : Space) ≤ d.M high)

theorem diamond_five (d : Diagram Diamond T) (t : Tower T) (detect : Detects d t) (N : Space) :
    N ∈ Lat T ↔ N = ⊥ ∨ N = d.M a ∨ N = d.M b ∨ N = d.M c ∨ N = ⊤ := by
  have z : d.M low = ⊥ := d.bot
  have o := actual_top d t detect
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := classify d t detect N h
    cases i <;> simp [z, o]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · rw [← z]; exact d.member _
    · exact d.member _
    · exact d.member _
    · exact d.member _
    · rw [← o]; exact d.member _

theorem diamond_pair (d : Diagram Diamond T) (t : Tower T) (detect : Detects d t)
    {i j : Diamond} (hi : Middle i) (hj : Middle j) (hne : i ≠ j) :
    ¬ d.M i ≤ d.M j ∧ d.M i ⊓ d.M j = ⊥ ∧
      (d.M i ⊔ d.M j).topologicalClosure = ⊤ := by
  have hij : ¬ below i j := by simp [below, hi.1, hj.2, hne]
  have hji : ¬ below j i := by simp [below, hj.1, hi.2, Ne.symm hne]
  refine ⟨fun h => hij ((d.order i j).mp h), ?_, ?_⟩
  · have hm : d.M i ⊓ d.M j ∈ Lat T :=
      ⟨(d.member i).1.inter (d.member j).1,
       fun x hx => ⟨(d.member i).2 x hx.1, (d.member j).2 x hx.2⟩⟩
    obtain ⟨k, hk⟩ := classify d t detect _ hm
    have u : below k i := (d.order k i).mp (hk.le.trans inf_le_left)
    have v : below k j := (d.order k j).mp (hk.le.trans inf_le_right)
    have hkl : k = low := by
      rcases u with h | h | h
      · exact h
      · exact (hi.2 h).elim
      · exact (hij (h ▸ v)).elim
    rw [← hk, hkl]
    exact d.bot
  · have h : i ⊔ j = high := by
      change Diamond.join i j = high
      simp [Diamond.join, hij, hji]
    apply top_unique
    rw [← actual_top d t detect, ← h]
    exact d.join _ _

#print axioms diamond_five
#print axioms diamond_pair
#print axioms poly_invariant
#print axioms common_detector
#print axioms Tower.score_le
#print axioms Tower.propagate
#print axioms Tower.exclude
#print axioms classify
#print axioms exact_lattice
end JoinLimit

namespace JoinLimit
noncomputable section
open Filter Topology Submodule
open scoped InnerProductSpace
variable {L : Type} [SemilatticeSup L] [OrderBot L] [Finite L] {T : Op}

theorem positive_minimum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Set (E × E)) (hs : IsCompact s) (W : Set (E →L[ℂ] E))
    (pos : ∀ z ∈ s, ∃ A ∈ W, 0 < score A z.1 z.2) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ s, ∃ A ∈ W, μ ≤ score A z.1 z.2 := by
  apply hs.induction_on (p := fun u => ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ u, ∃ A ∈ W, μ ≤ score A z.1 z.2)
  · exact ⟨1, one_pos, by simp⟩
  · rintro _ _ h ⟨m, hm, hm'⟩
    exact ⟨m, hm, fun z hz => hm' _ (h hz)⟩
  · rintro _ _ ⟨m, hm, hm'⟩ ⟨n, hn, hn'⟩
    refine ⟨min m n, lt_min hm hn, ?_⟩
    rintro z (hz | hz)
    · obtain ⟨A, ha, h⟩ := hm' z hz
      exact ⟨A, ha, (min_le_left _ _).trans h⟩
    · obtain ⟨A, ha, h⟩ := hn' z hz
      exact ⟨A, ha, (min_le_right _ _).trans h⟩
  · intro z hz
    obtain ⟨A, ha, h⟩ := pos z hz
    obtain ⟨m, hm, hm'⟩ := exists_between h
    have hc : Continuous (fun u : E × E => score A u.1 u.2) :=
      Complex.continuous_re.comp ((A.continuous.comp continuous_fst).inner continuous_snd)
    refine ⟨{u | m < score A u.1 u.2}, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const hc).mem_nhds hm'), m, hm, ?_⟩
    exact fun _ hu => ⟨A, ha, le_of_lt hu⟩

def Ready (d : Diagram L T) (A : ℕ → L → Space) (n : ℕ) (a : L) (z : H × H) : Prop :=
  z.1 ∉ d.M a ∧ ∀ i, ¬ i ≤ a → z.2 ∉ (A n i)ᗮ

def SafeAt (d : Diagram L T) (A : ℕ → L → Space) (n : ℕ) (a : L) (z : H × H) : Prop :=
  ∀ b, ¬ Ready d A n a b → (1:ℝ) / (n+1) ≤ dist z b

def window (d : Diagram L T) (t : Tower T) (A : ℕ → L → Space) (n : ℕ) : Set (H × H) :=
  {z | z.1 ∈ t.K (n+1) ∧ z.2 ∈ t.K (n+1) ∧ ‖z‖ ≤ (n:ℝ)+1 ∧
    ∃ a, SafeAt d A n a (t.left n z.1, t.right n z.2)}

structure Layers (d : Diagram L T) (t : Tower T) where
  A : ℕ → L → Space
  grow : Monotone A
  span : ∀ i, d.M i ≤ (⨆ n, A n i).topologicalClosure
  trial : ∀ᶠ n in (atTop : Filter ℕ), ∃ k ≥ n, ∃ μ : ℝ, 0 < μ ∧
    4 * t.rem (k+1) * ((k:ℝ)+1) ≤ μ ∧
    ∀ z ∈ window d t A k, ∃ U ∈ t.W (k+1), μ ≤ score U z.1 z.2

namespace Layers
variable {d : Diagram L T} {t : Tower T} (l : Layers d t)

omit [Finite L] in
private theorem sees {i : L} {w : H} (h : w ∉ (d.M i)ᗮ) :
    ∀ᶠ n in atTop, w ∉ (l.A n i)ᗮ := by
  have hex : ∃ n, w ∉ (l.A n i)ᗮ := by
    by_contra! h0
    apply h
    suffices d.M i ≤ (ℂ ∙ w)ᗮ from
      (mem_orthogonal _ _).mpr (fun x hx => mem_orthogonal_singleton_iff_inner_left.mp (this hx))
    apply (l.span i).trans
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    exact iSup_le fun n x hx => mem_orthogonal_singleton_iff_inner_left.mpr
      (inner_right_of_mem_orthogonal hx (h0 n))
  obtain ⟨m, hm⟩ := hex
  filter_upwards [eventually_ge_atTop m] with n hn
  exact fun h' => hm (orthogonal_le (l.grow hn i) h')

private theorem neighborhood {v w : H} {a : L} (hv : v ∉ d.M a)
    (hw : ∀ i, ¬ i ≤ a → w ∉ (d.M i)ᗮ) :
    ∃ m, ∃ r : ℝ, 0 < r ∧ ∀ n ≥ m, ∀ z : H × H, dist z (v,w) < r → Ready d l.A n a z := by
  have hev : ∀ᶠ n in atTop, ∀ i ∈ {i | ¬i ≤ a}, w ∉ (l.A n i)ᗮ :=
    (eventually_all_finite (Set.toFinite _)).mpr (fun i hi => l.sees (hw i hi))
  obtain ⟨m, hm⟩ := hev.exists
  have ne : ∀ᶠ z : H × H in 𝓝 (v,w), ∀ i ∈ {i | ¬i ≤ a}, z.2 ∉ (l.A m i)ᗮ := by
    apply (eventually_all_finite (Set.toFinite _)).mpr
    intro i hi
    exact ((l.A m i).isClosed_orthogonal.isOpen_compl.preimage
      (continuous_snd : Continuous (Prod.snd : H × H → H))).eventually_mem
      (x := (v,w)) (hm i hi)
  have nv : ∀ᶠ z : H × H in 𝓝 (v,w), z.1 ∉ d.M a :=
    ((d.member a).1.isOpen_compl.preimage
      (continuous_fst : Continuous (Prod.fst : H × H → H))).eventually_mem (x := (v,w)) hv
  obtain ⟨r, hr, ball⟩ := Metric.eventually_nhds_iff.mp (nv.and ne)
  refine ⟨m, r, hr, fun n hn z hz => ⟨(ball hz).1, ?_⟩⟩
  intro i hi hmem
  exact (ball hz).2 i hi (orthogonal_le (l.grow hn i) hmem)

omit [Finite L] in
private theorem endpoint {k : ℕ} {p x v : H} (hp : p ∈ t.K k) (hx : x ∈ t.K (k+1))
    {r : ℝ} (hr : 0 < r) (h : ‖x-p‖ ^ 2 < r ^ 2) (hpv : ‖p-v‖ < r) :
    dist (t.left k x) v < 3*r ∧ dist (t.right k x) v < 3*r := by
  have h1 := (t.slots k _ ((t.K (k+1)).sub_mem hx (t.inc (Nat.le_succ _) hp))).2.2
  rw [map_sub, map_sub, (t.fix k p hp).1, (t.fix k p hp).2] at h1
  have h2 : ‖t.left k x-p‖ < 2*r := by nlinarith [sq_nonneg ‖t.right k x-p‖]
  have h3 : ‖t.right k x-p‖ < 2*r := by nlinarith [sq_nonneg ‖t.left k x-p‖]
  rw [← dist_eq_norm] at h2 h3 hpv
  constructor
  · linarith only [dist_triangle (t.left k x) p v, h2, hpv]
  · linarith only [dist_triangle (t.right k x) p v, h3, hpv]

omit [Finite L] in
private theorem near_norm {p x v : H} {r : ℝ} (hr : 0 < r) (h : ‖x-p‖ ^ 2 < r ^ 2)
    (hpv : ‖p-v‖ < r) : ‖x‖ < ‖v‖ + 2*r := by
  have h1 : ‖x-p‖ < r := by nlinarith
  linarith only [h1, hpv, norm_le_norm_sub_add x p, norm_le_norm_sub_add p v]

omit [Finite L] in
private theorem inner_window {k : ℕ} {p q x y v w : H} {a : L} {r : ℝ} (hr : 0 < r)
    (hp : p ∈ t.K k) (hq : q ∈ t.K k) (hx : x ∈ t.K (k+1)) (hy : y ∈ t.K (k+1))
    (h : mass (x-p) (y-q) < r^2) (hpv : ‖p-v‖ < r) (hqw : ‖q-w‖ < r)
    (kv : ‖v‖ + 2*r ≤ (k:ℝ)+1) (kw : ‖w‖ + 2*r ≤ (k:ℝ)+1)
    (kr : (1:ℝ)/((k:ℝ)+1) ≤ r)
    (hball : ∀ z : H × H, dist z (v,w) < 4*r → Ready d l.A k a z) :
    (x,y) ∈ window d t l.A k := by
  unfold mass at h
  have hx' : ‖x-p‖^2 < r^2 := by linarith [sq_nonneg ‖y-q‖]
  have hy' : ‖y-q‖^2 < r^2 := by linarith [sq_nonneg ‖x-p‖]
  refine ⟨hx, hy, max_le ((near_norm hr hx' hpv).le.trans kv)
    ((near_norm hr hy' hqw).le.trans kw), a, ?_⟩
  let u : H × H := (t.left k x, t.right k y)
  have hu : dist u (v,w) < 3*r := max_lt (endpoint hp hx hr hx' hpv).1
    (endpoint hq hy hr hy' hqw).2
  intro b hb
  change (1:ℝ)/((k:ℝ)+1) ≤ dist u b
  by_contra! hbad
  apply hb (hball b _)
  linarith only [dist_triangle b u (v,w), dist_comm b u, hu, hbad, kr]

include l in
theorem detects : Detects d t := by
  intro a v w hv hw
  obtain ⟨m, R, hR, hball⟩ := l.neighborhood hv hw
  let r := R / 4
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨p, hp, pl⟩ := t.dense v
  obtain ⟨q, hq, ql⟩ := t.dense w
  have large : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ok : ∀ᶠ k : ℕ in atTop, m ≤ k ∧ mass v w ≤ (k:ℝ)+1 ∧ ‖v‖ + 2*r ≤ (k:ℝ)+1 ∧
      ‖w‖ + 2*r ≤ (k:ℝ)+1 ∧ (1:ℝ)/((k:ℝ)+1) ≤ r ∧ ‖p k-v‖ < r/4 ∧ ‖q k-w‖ < r/4 := by
    filter_upwards [eventually_ge_atTop m, large.eventually (eventually_ge_atTop (mass v w)),
      large.eventually (eventually_ge_atTop (‖v‖ + 2*r)),
      large.eventually (eventually_ge_atTop (‖w‖ + 2*r)),
      large.eventually (eventually_ge_atTop (1/r)), Metric.tendsto_nhds.mp pl (r/4) (by positivity),
      Metric.tendsto_nhds.mp ql (r/4) (by positivity)] with k hk h0 h1 h2 h3 h4 h5
    rw [dist_eq_norm] at h4 h5
    exact ⟨hk, h0, h1, h2, (div_le_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact (div_le_iff₀ hr).mp h3), h4, h5⟩
  obtain ⟨n, hn⟩ := eventually_atTop.1 ok
  obtain ⟨b, hb, k, hbk, μ, hμ, budget, test⟩ := ( (eventually_ge_atTop n).and l.trial).exists
  obtain ⟨hkm, hk0, hk1, hk2, hk3, hk4, hk5⟩ := hn k (hb.trans hbk)
  let C := μ / r^2
  have hc : 0 < C := by unfold C; positivity
  have ce : C * r^2 = μ := div_mul_cancel₀ _ (by positivity)
  refine ⟨⟨k+1, p k, q k, t.inc (Nat.le_succ k) (hp k), t.inc (Nat.le_succ k) (hq k),
    μ, C, hc.le, ?_, ?_⟩⟩
  · have hm : mass (v-p k) (w-q k) < r^2 / 2 := by
      rw [norm_sub_rev] at hk4 hk5
      unfold mass
      nlinarith [norm_nonneg (v-p k), norm_nonneg (w-q k)]
    linarith only [budget, hμ, ce, mul_lt_mul_of_pos_left hm hc,
      mul_le_mul_of_nonneg_left hk0 (t.pos (k+1))]
  · intro x hx y hy
    by_cases h : mass (x-p k) (y-q k) < r^2
    · have win := l.inner_window hr (hp k) (hq k) hx hy h (by linarith only [hk4, hr])
        (by linarith only [hk5, hr]) hk1 hk2 hk3 (a := a)
        (fun z hz => hball k hkm z (by simpa only [r, mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)] using hz))
      obtain ⟨U, hu, hu'⟩ := test _ win
      refine ⟨U, hu, hu'.trans (le_add_of_nonneg_right ?_)⟩
      unfold mass
      positivity
    · refine ⟨0, t.zero _, ?_⟩
      have hz : score 0 x y = 0 := by simp [score]
      rw [hz, zero_add, ← ce]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt h) hc.le

end Layers

open Diamond

theorem realization_of_layers (d : Diagram L T) (t : Tower T) (l : Layers d t) :
    ∃ e : L ≃o ↥(Lat T), ∀ i, (e i).val = d.M i := exact_lattice d t l.detects

theorem diamond_of_layers (d : Diagram Diamond T) (t : Tower T) (l : Layers d t) :
    (∀ N : Space, N ∈ Lat T ↔ N = ⊥ ∨ N = d.M a ∨ N = d.M b ∨ N = d.M c ∨ N = ⊤) ∧
    (∀ i j, Middle i → Middle j → i ≠ j → ¬ d.M i ≤ d.M j ∧ d.M i ⊓ d.M j = ⊥ ∧
      (d.M i ⊔ d.M j).topologicalClosure = ⊤) :=
  ⟨diamond_five d t l.detects, fun _ _ => diamond_pair d t l.detects⟩

#print axioms positive_minimum
#print axioms Layers.detects
#print axioms realization_of_layers
#print axioms diamond_of_layers
end
end JoinLimit

/- Construction of the limit from quantitative data at successive stages. -/
namespace JoinLimit
noncomputable section
open Filter Topology Submodule

structure Stages where
  S : ℕ → Op
  width : ℕ → ℝ
  vanish : Tendsto width atTop (𝓝 0)
  nonneg : ∀ n, 0 ≤ width n
  start : ‖S 0‖ + width 0 < 1
  step : ∀ n, ‖S (n+1) - S n‖ ≤ width n - width (n+1)
  degree : ℕ → ℕ
  pos : ∀ n, 0 < degree n
  nil : ∀ n, S n ^ degree n = 0
  small : ∀ n, (degree n : ℝ) * width n ≤ (1 / ((n:ℝ)+1)) ^ degree n

namespace Stages
variable (s : Stages)

local instance : Nontrivial H := by
  let x : H := lp.single 2 0 1
  refine ⟨x, 0, fun h => ?_⟩
  have a := congrArg (fun v : H => v 0) h
  simp [x] at a

theorem tails {n m : ℕ} (h : n ≤ m) : dist (s.S m) (s.S n) ≤ s.width n - s.width m := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have h := s.step m
    rw [← dist_eq_norm] at h
    exact (dist_triangle _ (s.S m) _).trans (by linarith only [h, ih])

theorem bound (n : ℕ) : ‖s.S n‖ ≤ 1 := by
  have h := s.tails (Nat.zero_le n)
  rw [dist_eq_norm] at h
  linarith only [h, s.nonneg n, s.start, norm_le_norm_sub_add (s.S n) (s.S 0)]

theorem converges : ∃ T : Op, Tendsto s.S atTop (𝓝 T) ∧ ∀ n, ‖T - s.S n‖ ≤ s.width n := by
  have hc : CauchySeq s.S := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N, hN⟩ := (s.vanish.eventually (gt_mem_nhds (half_pos he))).exists
    change s.width N < ε/2 at hN
    refine ⟨N, fun i hi j hj => (dist_triangle _ (s.S N) _).trans_lt ?_⟩
    rw [dist_comm (s.S N)]
    linarith only [s.tails hi, s.tails hj, s.nonneg i, s.nonneg j, hN]
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨T, hT, fun n => ?_⟩
  rw [← dist_eq_norm]
  apply le_of_tendsto (hT.dist (tendsto_const_nhds (x := s.S n)))
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (s.tails hm).trans (sub_le_self _ (s.nonneg m))

theorem power_error {T U : Op} (hT : ‖T‖ ≤ 1) (hU : ‖U‖ ≤ 1) (n : ℕ) :
    ‖T^n - U^n‖ ≤ (n:ℝ) * ‖T-U‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ‖U^n‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hU)
    have id : T^(n+1)-U^(n+1) = (T^n-U^n)*T + U^n*(T-U) := by
      rw [pow_succ, pow_succ, sub_mul, mul_sub, sub_add_sub_cancel]
    rw [id, Nat.cast_succ, add_mul, one_mul]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hT).trans ih)
    · exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)

theorem limit_properties {T : Op} (h : ∀ n, ‖T - s.S n‖ ≤ s.width n) :
    ‖T‖ < 1 ∧ spectralRadius ℂ T = 0 := by
  have ht : ‖T‖ < 1 := by linarith only [s.start, h 0, norm_le_norm_sub_add T (s.S 0)]
  refine ⟨ht, le_antisymm ?_ bot_le⟩
  unfold spectralRadius
  refine iSup_le (fun z => iSup_le (fun hz => ?_))
  suffices z = 0 by simp [this]
  by_contra hn
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hn)
  have err := power_error ht.le (s.bound n) (s.degree n)
  rw [s.nil, sub_zero] at err
  have hp := (spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow T (s.degree n) hz)).trans
    (err.trans ((mul_le_mul_of_nonneg_left (h n) (Nat.cast_nonneg _)).trans (s.small n)))
  rw [norm_pow] at hp
  exact (not_le_of_gt (pow_lt_pow_left₀ hn (by positivity) (s.pos n).ne')) hp

theorem exists_limit : ∃ T : Op, Tendsto s.S atTop (𝓝 T) ∧ (∀ n, ‖T - s.S n‖ ≤ s.width n) ∧
    ‖T‖ < 1 ∧ spectralRadius ℂ T = 0 := by
  obtain ⟨T, ht, h⟩ := s.converges
  exact ⟨T, ht, h, s.limit_properties h⟩

end Stages
#print axioms Stages.power_error
#print axioms Stages.tails
#print axioms Stages.bound
#print axioms Stages.converges
#print axioms Stages.limit_properties
#print axioms Stages.exists_limit
end
end JoinLimit

namespace JoinLimit
noncomputable section
open Filter Topology Submodule

/-- Pure colours only. No commutation of intersections and closures. -/
structure Colours (L : Type) [SemilatticeSup L] [OrderBot L] (s : Stages) where
  A : ℕ → L → Space
  grow : Monotone A
  bot : ∀ n, A n ⊥ = ⊥
  stable : ∀ n i, Invariant (s.S n) (A n i)
  add : ∀ i b c, i ≤ b ⊔ c → ∀ n, ∀ x ∈ A n i, ∀ r : ℝ, 0 < r →
    ∃ m, ∃ y ∈ A m b, ∃ z ∈ A m c, dist x (y+z) < r
  apart : ∀ i a, ¬ i ≤ a → ∃ n, ∃ x ∈ A n i, ∃ r : ℝ, 0 < r ∧
    ∀ m, ∀ y ∈ A m a, r ≤ dist x y

namespace Colours
variable {L : Type} [SemilatticeSup L] [OrderBot L] {s : Stages} (g : Colours L s)

def space (i : L) : Space := (⨆ n, g.A n i).topologicalClosure

theorem inside (n : ℕ) (i : L) : g.A n i ≤ g.space i :=
  (le_iSup (fun m => g.A m i) n).trans (Submodule.le_topologicalClosure _)

theorem zero_space : g.space ⊥ = ⊥ := by
  apply bot_unique
  refine Submodule.topologicalClosure_minimal _ (iSup_le fun n => (g.bot n).le) ?_
  simp

theorem closed_join {i b c : L} (h : i ≤ b ⊔ c) :
    g.space i ≤ (g.space b ⊔ g.space c).topologicalClosure := by
  refine Submodule.topologicalClosure_minimal _ (iSup_le fun n x hx => ?_)
    (Submodule.isClosed_topologicalClosure _)
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨m, y, hy, z, hz, e⟩ := g.add i b c h n x hx ε he
  exact ⟨y+z, Submodule.add_mem_sup (g.inside m b hy) (g.inside m c hz), e⟩

theorem reflects (i a : L) : g.space i ≤ g.space a ↔ i ≤ a := by
  constructor
  · intro h
    by_contra hna
    obtain ⟨n,x,hx,r,hr,sep⟩ := g.apart i a hna
    have hm : x ∈ closure ((⨆ n, g.A n a : Space) : Set H) := h (g.inside n i hx)
    obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hm r hr
    have hg : Monotone (fun k => g.A k a) := fun _ _ hij => g.grow hij a
    obtain ⟨m, hmy⟩ := (Submodule.mem_iSup_of_directed _ hg.directed_le).mp hy
    exact (sep m y hmy).not_gt hxy
  · intro h
    have hm := g.closed_join (b := a) (c := a) (h.trans le_sup_left)
    rw [sup_idem] at hm
    exact hm.trans ((g.space a).topologicalClosure_minimal le_rfl (isClosed_topologicalClosure _))

theorem limit_stable {T : Op} (ht : Tendsto s.S atTop (𝓝 T)) (i : L) :
    Invariant T (g.space i) := by
  have hc : IsClosed (g.space i : Set H) := isClosed_topologicalClosure _
  have le : g.space i ≤ (g.space i).comap T.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun n x hx => ?_)
      (hc.preimage T.continuous)
    have hev : Continuous (fun F : Op => F x) := continuous_id.clm_apply continuous_const
    have hxlim : Tendsto (fun m => s.S m x) atTop (𝓝 (T x)) := (hev.tendsto T).comp ht
    refine hc.mem_of_tendsto hxlim ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact g.inside m i (g.stable m i x (g.grow hm i hx))
  exact fun _ hx => le hx

def diagram {T : Op} (ht : Tendsto s.S atTop (𝓝 T)) : Diagram L T where
  M := g.space
  member i := ⟨isClosed_topologicalClosure _, g.limit_stable ht i⟩
  bot := g.zero_space
  order := g.reflects
  join _ _ := g.closed_join le_rfl

end Colours
#print axioms Colours.inside
#print axioms Colours.zero_space
#print axioms Colours.closed_join
#print axioms Colours.reflects
#print axioms Colours.limit_stable
end
end JoinLimit

namespace JoinLimit
noncomputable section
open Filter Topology Submodule

/-- The representatives are chosen at a finite stage, before the limit exists. -/
def Priced (s : Stages) (n : ℕ) (ε : ℝ) (C : Op) :=
  ∃ (I : Finset ℕ) (c : ℕ → ℂ), C = ∑ j ∈ I, c j • (s.S n)^j ∧
    (∑ j ∈ I, ‖c j‖ * (j:ℝ)) * s.width n ≤ ε

theorem priced_certified {s : Stages} {n : ℕ} {ε : ℝ} {C T : Op} (h : Priced s n ε C)
    (ht : ‖T‖ ≤ 1) (tail : ‖T - s.S n‖ ≤ s.width n) : Certified T ε C := by
  obtain ⟨I,c,rfl,he⟩ := h
  refine ⟨∑ j ∈ I, c j • T^j, ?_, ?_⟩
  · let B := Algebra.adjoin ℂ ({T} : Set Op)
    have hm : T ∈ B := Algebra.subset_adjoin (Set.mem_singleton _)
    exact B.sum_mem (fun j _ => B.smul_mem (B.pow_mem hm j) _)
  · rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_ he)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [← smul_sub, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Stages.power_error ht (s.bound n) j).trans
      (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg j))) (norm_nonneg _)

/-- A one-step polynomial interpolation requirement, with no reference to a limit. -/
def Splits (s : Stages) (f : Frame) :=
  ∀ n, ∀ A ∈ f.W n, ∀ B ∈ f.W n, ∃ C ∈ f.W (n+1), Priced s (n+1) (f.tol (n+1)) C ∧
    ∀ x ∈ f.K (n+1), ∀ y ∈ f.K (n+1),
      (score A (f.left n x) (f.left n y) + score B (f.right n x) (f.right n y)) / 2 ≤
        score C x y + (f.rem n - f.rem (n+1)) * mass x y

def assemble {s : Stages} {f : Frame} (h : Splits s f) {T : Op}
    (ht : ‖T‖ ≤ 1) (tail : ∀ n, ‖T - s.S n‖ ≤ s.width n) : Tower T where
  toFrame := f
  split := by
    intro n A ha B hb
    obtain ⟨C,hc,price,ineq⟩ := h n A ha B hb
    exact ⟨C,hc,priced_certified price ht (tail _),ineq⟩

#print axioms priced_certified
end
end JoinLimit

namespace JoinLimit
noncomputable section
open Filter Topology Submodule Diamond
variable {L : Type} [SemilatticeSup L] [OrderBot L] {s : Stages}

def old (g : Colours L s) (n : ℕ) (a : L) : Space := ⨆ i, ⨆ (_ : i ≤ a), g.A n i

def FiniteTest (g : Colours L s) (n : ℕ) (a : L) (z : H × H) :=
  z.1 ∉ old g n a ∧ ∀ i, ¬ i ≤ a → z.2 ∉ (g.A n i)ᗮ

def Checks (g : Colours L s) (f : Frame) :=
  ∀ n, ∃ k ≥ n, ∃ μ : ℝ, 0 < μ ∧ 4 * f.rem (k+1) * ((k:ℝ)+1) ≤ μ ∧
    ∀ x ∈ f.K (k+1), ∀ y ∈ f.K (k+1), ‖(x,y)‖ ≤ (k:ℝ)+1 → ∀ a,
      (∀ b, ¬ FiniteTest g k a b → (1:ℝ) / (k+1) ≤ dist (f.left k x, f.right k y) b) →
      ∃ U ∈ f.W (k+1), μ ≤ score U x y

private theorem ready_finite (g : Colours L s) {T : Op} (ht : Tendsto s.S atTop (𝓝 T))
    (n : ℕ) (a : L) (z : H × H) (h : Ready (g.diagram ht) g.A n a z) : FiniteTest g n a z := by
  have hs : old g n a ≤ g.space a :=
    iSup_le fun i => iSup_le fun hi => (g.inside n i).trans ((g.reflects i a).mpr hi)
  exact ⟨fun h0 => h.1 (hs h0), h.2⟩

def makeLayers {g : Colours L s} {f : Frame} (split : Splits s f) (test : Checks g f)
    {T : Op} (ht : Tendsto s.S atTop (𝓝 T)) (hT : ‖T‖ ≤ 1)
    (tail : ∀ n, ‖T - s.S n‖ ≤ s.width n) :
    Layers (g.diagram ht) (assemble split hT tail) where
  A := g.A
  grow := g.grow
  span := fun _ => le_rfl
  trial := by
    apply Eventually.of_forall
    intro n
    obtain ⟨k, hk, μ, hm, hcost, hx⟩ := test n
    refine ⟨k, hk, μ, hm, hcost, ?_⟩
    rintro ⟨x,y⟩ ⟨hx1,hy,hxy,a,ha⟩
    exact hx x hx1 y hy hxy a (fun b hb => ha b (fun h => hb (ready_finite g ht k a b h)))

variable [Finite L]

theorem from_stages (g : Colours L s) (f : Frame) (split : Splits s f) (test : Checks g f) :
    ∃ T : Op, Tendsto s.S atTop (𝓝 T) ∧ ‖T‖ < 1 ∧ spectralRadius ℂ T = 0 ∧
      ∃ e : L ≃o ↥(Lat T), ∀ i, (e i).val = g.space i := by
  obtain ⟨T, ht, tail, bound, rad⟩ := s.exists_limit
  exact ⟨T, ht, bound, rad, realization_of_layers _ _ (makeLayers split test ht bound.le tail)⟩

theorem diamond_from_stages (g : Colours Diamond s) (f : Frame) (split : Splits s f)
    (test : Checks g f) : ∃ T : Op, Tendsto s.S atTop (𝓝 T) ∧ ‖T‖ < 1 ∧
    spectralRadius ℂ T = 0 ∧
    (∀ N : Space, N ∈ Lat T ↔ N = ⊥ ∨ N = g.space a ∨ N = g.space b ∨ N = g.space c ∨ N = ⊤) ∧
    (∀ i j, Middle i → Middle j → i ≠ j → ¬ g.space i ≤ g.space j ∧ g.space i ⊓ g.space j = ⊥ ∧
      (g.space i ⊔ g.space j).topologicalClosure = ⊤) := by
  obtain ⟨T, ht, tail, bound, rad⟩ := s.exists_limit
  exact ⟨T, ht, bound, rad, diamond_of_layers _ _ (makeLayers split test ht bound.le tail)⟩

#print axioms from_stages
#print axioms diamond_from_stages
end
end JoinLimit

namespace JoinLimit
noncomputable section
open Filter Topology Submodule
variable {L : Type} [SemilatticeSup L] [OrderBot L] {s : Stages}

/-- The actual quotient B / A for A ≤ B. -/
abbrev Gap (A B : Space) := ↥B ⧸ (A.comap B.subtype)

def Large (g : Colours L s) : Prop :=
  ∀ a b, a < b → ∀ D : ℕ, ∃ n, D < Module.finrank ℂ (g.A n b) ∧
    ∀ x ∈ g.A n b, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ ∀ m, ∀ y ∈ g.A m a, r ≤ dist x y

theorem infinite_gap (g : Colours L s) (large : Large g) {a b : L} (h : a < b) :
    ¬ FiniteDimensional ℂ (Gap (g.space a) (g.space b)) := by
  intro fin
  obtain ⟨n, hd, hsep⟩ := large a b h (Module.finrank ℂ (Gap (g.space a) (g.space b)))
  let Q := (g.space a).comap (g.space b).subtype
  let F := Q.mkQ.comp (Submodule.inclusion (g.inside n b))
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hm : x.val ∈ g.space a := (Submodule.Quotient.mk_eq_zero Q).mp hx
    apply Subtype.ext
    change x.val = 0
    by_contra hn
    obtain ⟨r, hr, hs⟩ := hsep _ x.property hn
    have hx' : x.val ∈ closure ((⨆ m, g.A m a : Space) : Set H) := hm
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx' r hr
    have hg : Monotone (fun k => g.A k a) := fun _ _ hij => g.grow hij a
    obtain ⟨m, hmy⟩ := (Submodule.mem_iSup_of_directed _ hg.directed_le).mp hy
    exact (hs m y hmy).not_gt hxy
  exact hd.not_ge (LinearMap.finrank_le_finrank_of_injective inj)

/-- Exact target, independent of every construction interface. -/
def Goal (L : Type) [PartialOrder L] : Prop :=
  ∃ T : Op, ‖T‖ < 1 ∧ spectralRadius ℂ T = 0 ∧
    ∃ e : L ≃o ↥(Lat T), ∀ a b, a < b → ¬ FiniteDimensional ℂ (Gap (e a).val (e b).val)

structure Construction (L : Type) [SemilatticeSup L] [OrderBot L] where
  stages : Stages
  colours : Colours L stages
  frame : Frame
  split : Splits stages frame
  tests : Checks colours frame
  large : Large colours

theorem reduce [Finite L] (h : Nonempty (Construction L)) : Goal L := by
  obtain ⟨q⟩ := h
  obtain ⟨T, _, ht, rad, e, he⟩ := from_stages q.colours q.frame q.split q.tests
  refine ⟨T, ht, rad, e, fun a b hab => ?_⟩
  let InfiniteQuotient (A B : Space) := ¬ FiniteDimensional ℂ (Gap A B)
  change InfiniteQuotient (e a).val (e b).val
  rw [he a, he b]
  exact infinite_gap q.colours q.large hab

theorem reduce_diamond (h : Nonempty (Construction Diamond)) : Goal Diamond := reduce h

#print axioms infinite_gap
#print axioms reduce
#print axioms reduce_diamond
#print Lat
#print Gap
#print Goal
#check @reduce
#check @reduce_diamond
end
end JoinLimit

namespace JoinLimit
noncomputable section
open Filter Topology Submodule
/-- An adjustable retraction for a single cut. Nothing requires a common
    retraction for two different cuts, which would obstruct the joins. -/
structure Cut where
  K : ℕ → Space
  inc : Monotone K
  M : ℕ → Space
  grow : Monotone M
  closed : ∀ n, IsClosed (M n : Set H)
  R : ℕ → Op
  fix : ∀ n, ∀ x ∈ K n, R n x = x
  back : ∀ n, ∀ y ∈ M (n+1), R n y ∈ M n
  weight : ℕ → ℝ
  pos : ∀ n, 0 < weight n
  cap : ∀ n, weight n ≤ 2
  step : ∀ n, weight n * ‖R n‖ ≤ weight (n+1)

namespace Cut
variable (d : Cut)

theorem pull {n m : ℕ} (h : n ≤ m) {x : H} (hx : x ∈ d.K n) :
    ∀ y ∈ d.M m, ∃ z ∈ d.M n, d.weight n * dist x z ≤ d.weight m * dist x y := by
  induction m, h using Nat.le_induction with
  | base => exact fun y hy => ⟨y, hy, le_rfl⟩
  | succ m hn ih =>
    intro y hy
    obtain ⟨z, hz, he⟩ := ih _ (d.back m y hy)
    refine ⟨z, hz, he.trans ?_⟩
    have hb := (d.R m).le_opNorm (x-y)
    rw [map_sub, d.fix m x (d.inc hn hx)] at hb
    rw [dist_eq_norm, dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left hb (d.pos _).le).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (d.step m) (norm_nonneg _))

theorem apart {n : ℕ} {x : H} (hx : x ∈ d.K n) (hm : x ∉ d.M n) :
    ∃ r : ℝ, 0 < r ∧ ∀ m, ∀ y ∈ d.M m, r ≤ dist x y := by
  obtain ⟨ε, he, hball⟩ := Metric.isOpen_iff.mp (d.closed n).isOpen_compl x hm
  have lower : ∀ z ∈ d.M n, ε ≤ dist x z := by
    intro z hz
    by_contra! hh
    rw [dist_comm] at hh
    exact hball (Metric.mem_ball.mpr hh) hz
  have hw := d.pos n
  refine ⟨d.weight n * ε / 2, by positivity, ?_⟩
  intro m y hy
  obtain ⟨z, hz, bound⟩ := d.pull (le_max_left n m) hx y (d.grow (le_max_right n m) hy)
  have h1 := mul_le_mul_of_nonneg_left (lower z hz) hw.le
  have h2 := mul_le_mul_of_nonneg_right (d.cap (max n m)) (dist_nonneg (x := x) (y := y))
  linarith only [bound, h1, h2]

end Cut
#print axioms Cut.pull
#print axioms Cut.apart
end
end JoinLimit

namespace JoinLimit
open Filter Topology Submodule

/-- How a diagonal pair of columns forces a particular join. -/
structure Columns (A : ℕ → Space) (B C : ℕ → Space) where
  pair : ∀ n, ∀ x ∈ A n, ∀ k ≥ n, ∃ m, ∃ u e : H,
    x + u ∈ B m ∧ -(u + e) ∈ C m ∧ ‖e‖ ≤ ‖x‖ / ((k:ℝ)+1)

theorem columns_join {A B C : ℕ → Space} (cols : Columns A B C)
    (n : ℕ) (x : H) (hx : x ∈ A n) (r : ℝ) (hr : 0 < r) :
    ∃ m, ∃ y ∈ B m, ∃ z ∈ C m, dist x (y+z) < r := by
  obtain ⟨j,hj⟩ := exists_nat_gt (‖x‖ / r)
  let k := max j n
  have hjk : (j:ℝ) ≤ k := by exact_mod_cast le_max_left j n
  have hk : ‖x‖ / r < (k:ℝ)+1 := by linarith
  obtain ⟨m,u,e,hy,hz,he⟩ := cols.pair _ _ hx k (le_max_right _ _)
  refine ⟨m,_,hy,_,hz,?_⟩
  rw [dist_eq_norm, ← sub_eq_add_neg, ← sub_sub, add_sub_cancel_right, sub_sub_cancel]
  exact he.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hr).mp hk))

/-- R is the old endpoint projection with a correction on one new coordinate.
    The corrections for different labels need not agree. -/
def repair (P D : Op) (b c : Prop) [Decidable b] [Decidable c] : Op :=
  if b ∧ ¬ c then P - D else P

theorem repaired_pair (P D : Op) (M : Space) (x u e : H) (b c : Prop)
    [Decidable b] [Decidable c] (du : D u = P x) (dx : D x = 0)
    (pu : P u = 0) (pe : P e = 0) (both : b → c → P x ∈ M) :
    (b → repair P D b c (x+u) ∈ M) ∧ (c → repair P D b c (u+e) ∈ M) := by
  constructor
  · intro hb
    by_cases hc : c
    · simpa [repair,hc,pu] using both hb hc
    · simp [repair,hb,hc,du,dx,pu]
  · intro hc
    simp [repair,hc,pu,pe]

#print axioms columns_join
#print axioms repaired_pair
end JoinLimit

namespace JoinLimit
open Filter Topology Submodule

structure LocalGeometry (L : Type) [SemilatticeSup L] [OrderBot L] where
  K : ℕ → Space
  A : ℕ → L → Space
  inside : ∀ n i, A n i ≤ K n
  grow : Monotone A
  bot : ∀ n, A n ⊥ = ⊥
  size : ∀ i, i ≠ ⊥ → ∀ D : ℕ, ∃ n, D < Module.finrank ℂ (A n i)
  cut : L → Cut
  same : ∀ a, (cut a).K = K
  lower : ∀ n a, A n a ≤ (cut a).M n
  direct : ∀ n i a, ¬ i ≤ a → ∀ x ∈ A n i, x ∈ (cut a).M n → x = 0
  pairs : ∀ i b c, i ≤ b ⊔ c → i ≠ ⊥ → b ≠ ⊥ → c ≠ ⊥ →
    Columns (fun n => A n i) (fun n => A n b) (fun n => A n c)

namespace LocalGeometry
variable {L : Type} [SemilatticeSup L] [OrderBot L] (g : LocalGeometry L)

theorem distance {n : ℕ} {i a : L} (h : ¬i ≤ a) {x : H} (hx : x ∈ g.A n i) (hne : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ m, ∀ y ∈ g.A m a, r ≤ dist x y := by
  have hk : x ∈ (g.cut a).K n := by rw [g.same]; exact g.inside n i hx
  obtain ⟨r,hr,hs⟩ := (g.cut a).apart hk (fun hy => hne (g.direct n i a h x hx hy))
  exact ⟨r,hr,fun m y hy => hs m y (g.lower m a hy)⟩

theorem add {i b c : L} (hi : i ≤ b ⊔ c) (n : ℕ) (x : H) (hx : x ∈ g.A n i)
    (r : ℝ) (hr : 0 < r) : ∃ m, ∃ y ∈ g.A m b, ∃ z ∈ g.A m c, dist x (y+z) < r := by
  by_cases iz : i = ⊥
  · rw [iz, g.bot, Submodule.mem_bot] at hx
    exact ⟨n, 0, (g.A n b).zero_mem, 0, (g.A n c).zero_mem, by simpa [hx] using hr⟩
  by_cases bz : b = ⊥
  · rw [bz, bot_sup_eq] at hi
    have cz : c ≠ ⊥ := fun h => iz (bot_unique (h ▸ hi))
    obtain ⟨m,y,hy,z,hz,he⟩ := columns_join
      (g.pairs i c c (hi.trans le_sup_left) iz cz cz) n x hx r hr
    exact ⟨m,0,(g.A m b).zero_mem,y+z,(g.A m c).add_mem hy hz, by simpa using he⟩
  by_cases cz : c = ⊥
  · rw [cz, sup_bot_eq] at hi
    obtain ⟨m,y,hy,z,hz,he⟩ := columns_join
      (g.pairs i b b (hi.trans le_sup_left) iz bz bz) n x hx r hr
    exact ⟨m,y+z,(g.A m b).add_mem hy hz,0,(g.A m c).zero_mem, by simpa using he⟩
  exact columns_join (g.pairs i b c hi iz bz cz) n x hx r hr

end LocalGeometry
#print axioms LocalGeometry.distance
#print axioms LocalGeometry.add
end JoinLimit

namespace JoinLimit
noncomputable section
open Filter Topology Submodule
variable {L : Type} [SemilatticeSup L] [OrderBot L] {s : Stages}

namespace LocalGeometry
variable (g : LocalGeometry L) (stable : ∀ n i, Invariant (s.S n) (g.A n i))

def colours (s : Stages) (stable : ∀ n i, Invariant (s.S n) (g.A n i)) : Colours L s where
  A := g.A
  grow := g.grow
  bot := g.bot
  stable := stable
  add := fun _ _ _ h => g.add h
  apart := by
    intro i a h
    obtain ⟨n, hn⟩ := g.size i (fun hi => h (hi ▸ bot_le)) 0
    have hnt : Nontrivial (g.A n i) := Module.nontrivial_of_finrank_pos hn
    obtain ⟨x, hx⟩ := exists_ne (0 : g.A n i)
    exact ⟨n,x.val,x.property,g.distance h x.property (fun he => hx (Subtype.ext he))⟩

theorem large : Large (g.colours s stable) := by
  intro a b h D
  obtain ⟨n, hn⟩ := g.size b (ne_bot_of_gt h) D
  exact ⟨n, hn, fun x hx hne => g.distance (not_le_of_gt h) hx hne⟩

end LocalGeometry

structure LocalData (L : Type) [SemilatticeSup L] [OrderBot L] where
  s : Stages
  g : LocalGeometry L
  stable : ∀ n i, Invariant (s.S n) (g.A n i)
  f : Frame
  same : f.K = g.K
  finite : ∀ n, FiniteDimensional ℂ (f.K n)
  split : Splits s f
  test : Checks (g.colours s stable) f

theorem local_reduction [Finite L] (q : LocalData L) : Goal L :=
  reduce ⟨⟨q.s, q.g.colours q.s q.stable, q.f, q.split, q.test, q.g.large q.stable⟩⟩

#print axioms LocalGeometry.large
#print axioms local_reduction
#check @local_reduction
end
end JoinLimit

namespace JoinLimit
open Submodule
namespace Chain
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A : (Submodule ℂ E)} {W : (E →L[ℂ] E)}

def Line (W : (E →L[ℂ] E)) (A : (Submodule ℂ E)) : Prop :=
  ∀ x ∈ A, x ≠ 0 → W x = 0 → ∀ y ∈ A, W y = 0 → ∃ c : ℂ, y = c • x

def Reaches (W : (E →L[ℂ] E)) (x y : E) : Prop := ∃ Q ∈ Algebra.adjoin ℂ ({W} : Set (E →L[ℂ] E)), Q x = y

private theorem iter (stable : Invariant W A) {x : E} (hx : x ∈ A) (m : ℕ) :
    (W^m) x ∈ A := by
  induction m with
  | zero => simpa using hx
  | succ m ih => rw [pow_succ', ContinuousLinearMap.mul_apply]; exact stable _ ih

private theorem killed {x : E} {m : ℕ} (hx : (W^m) x = 0) {n : ℕ} (h : m ≤ n) :
    (W^n) x = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, pow_add, ContinuousLinearMap.mul_apply, hx, map_zero]

private theorem shorten {x : E} {r m : ℕ} (hx : (W^r) x ≠ 0) (hm : (W^m) x = 0) :
    ∃ j, (W^r) ((W^j) x) ≠ 0 ∧ (W^(r+1)) ((W^j) x) = 0 := by
  classical
  have h : ∃ i, (W^i) x = 0 := ⟨m, hm⟩
  let t := Nat.find h
  have ht : (W^t) x = 0 := Nat.find_spec h
  have htr : r < t := lt_of_not_ge (fun hr => hx (killed ht hr))
  refine ⟨t - (r + 1), ?_, ?_⟩
  · rw [← ContinuousLinearMap.mul_apply, ← pow_add]
    exact Nat.find_min h (show r + (t - (r+1)) < t by omega)
  · rw [← ContinuousLinearMap.mul_apply, ← pow_add, Nat.add_sub_of_le htr]
    exact ht

/-- A terminal vector can be reached without computing Jordan coordinates. -/
theorem terminal (line : Line W A) (stable : Invariant W A) {x : E} (hx : x ∈ A)
    {m : ℕ} (kill : (W^m) x = 0) (r : ℕ) (live : (W^r) x ≠ 0) :
    ∀ y ∈ A, (W^(r+1)) y = 0 → Reaches W x y := by
  let P := Algebra.adjoin ℂ ({W} : Set (E →L[ℂ] E))
  have hW : W ∈ P := Algebra.subset_adjoin (Set.mem_singleton _)
  induction r with
  | zero =>
    intro y hy hzero
    obtain ⟨j,hj,hj'⟩ := shorten live kill
    simp only [pow_zero, ContinuousLinearMap.one_apply, zero_add, pow_one] at hj hj' hzero
    obtain ⟨c,hc⟩ := line _ (iter stable hx j) hj hj' y hy hzero
    exact ⟨_, P.smul_mem (P.pow_mem hW j) c, hc.symm⟩
  | succ r ih =>
    intro y hy hzero
    obtain ⟨j,hj,hj'⟩ := shorten live kill
    have hker : W ((W^(r+1)) ((W^j) x)) = 0 := by
      rw [← ContinuousLinearMap.mul_apply, ← pow_succ']; exact hj'
    have hyker : W ((W^(r+1)) y) = 0 := by
      rw [← ContinuousLinearMap.mul_apply, ← pow_succ']; exact hzero
    obtain ⟨c,hc⟩ := line _ (iter stable (iter stable hx j) (r+1)) hj hker
      _ (iter stable hy (r+1)) hyker
    have hsub := A.sub_mem hy (A.smul_mem c (iter stable hx j))
    obtain ⟨Q, hQ, eq⟩ := ih (fun h => live (killed h (Nat.le_succ r))) _ hsub (by
      rw [map_sub, map_smul, hc, sub_self])
    refine ⟨Q + c • (W^j), P.add_mem hQ (P.smul_mem (P.pow_mem hW j) c), ?_⟩
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, eq, sub_add_cancel]

/-- Reach using powers of degree at least B, as in (7). -/
theorem reach (line : Line W A) (stable : Invariant W A) {x b y : E}
    (hx : x ∈ A) (hb : b ∈ A) (hy : y ∈ A) {m r B : ℕ} (hr : 0 < r) (len : 2*r+B ≤ m)
    (nil : ∀ v ∈ A, (W^m) v = 0) (long : (W^(m-1)) b ≠ 0)
    (first : ∀ u ∈ A, (W^r) u ≠ x) (last : (W^r) y = 0) :
    Reaches W ((W^B) x) y := by
  have live : (W^(m-r-1)) ((W^r) b) ≠ 0 := by
    rw [← ContinuousLinearMap.mul_apply, ← pow_add, show m-r-1+r=m-1 by omega]
    exact long
  have live' : (W^(m-r)) x ≠ 0 := by
    intro hk
    obtain ⟨Q,hQ,hq⟩ := terminal line stable (iter stable hb r)
      (nil _ (iter stable hb r)) _ live x hx (by rw [show m-r-1+1=m-r by omega]; exact hk)
    have hQW : ∀ v, Q (W v) = W (Q v) := by
      clear hq
      induction hQ using Algebra.adjoin_induction with
      | mem z hz => obtain rfl := Set.mem_singleton_iff.mp hz; exact fun _ => rfl
      | algebraMap c => intro v; simp [Algebra.algebraMap_eq_smul_one]
      | add _ _ _ _ h1 h2 => intro v; simp only [ContinuousLinearMap.add_apply, h1, h2, map_add]
      | mul _ _ _ _ h1 h2 => intro v; simp only [ContinuousLinearMap.mul_apply, h1, h2]
    have comm : ∀ k : ℕ, Q ((W^k) b) = (W^k) (Q b) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ContinuousLinearMap.mul_apply, hQW, ih, ContinuousLinearMap.mul_apply]
    exact first (Q b) (poly_invariant stable hQ b hb) ((comm r).symm.trans hq)
  have hv : (W^(r-1)) ((W^B) x) ≠ 0 := by
    rw [← ContinuousLinearMap.mul_apply, ← pow_add]
    exact fun h => live' (killed h (by omega))
  exact terminal line stable (iter stable hx B) (nil _ (iter stable hx B)) _ hv y hy
    (by rw [show r-1+1=r by omega]; exact last)

end Chain
#print axioms Chain.terminal
#print axioms Chain.reach
end JoinLimit

namespace JoinLimit
noncomputable section
open Filter Topology Submodule
open scoped InnerProductSpace

/-- One-colour data at a testing step. P need not be orthogonal. -/
structure TestChain (A : Space) (W : Op) (U : Set Op) where
  m : ℕ
  r : ℕ
  B : ℕ
  pos : 0 < r
  len : 2*r+B ≤ m
  line : Chain.Line W A
  stable : Invariant W A
  nil : ∀ v ∈ A, (W^m) v = 0
  b : H
  hb : b ∈ A
  long : (W^(m-1)) b ≠ 0
  P : Op
  inside : ∀ v, P v ∈ A
  normal : ∀ Q ∈ Algebra.adjoin ℂ ({W} : Set Op), ∃ c : ℝ, 0 < c ∧
    (c:ℂ) • (Q * W^B * P) ∈ U

theorem hit {A : Space} {W : Op} {U : Set Op} (d : TestChain A W U) {x y z : H}
    (first : ∀ u ∈ A, (W^d.r) u ≠ d.P x) (hz : z ∈ A)
    (last : (W^d.r) z = 0) (hy : 0 < (⟪z,y⟫_ℂ).re) :
    ∃ V ∈ U, 0 < score V x y := by
  obtain ⟨Q,hQ,hq⟩ := Chain.reach d.line d.stable (d.inside x) d.hb hz d.pos d.len
    d.nil d.long first last
  obtain ⟨c,hc,hv⟩ := d.normal Q hQ
  refine ⟨_, hv, ?_⟩
  simp only [score, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply,
    hq, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos hc hy

variable {L : Type} [SemilatticeSup L] [OrderBot L] [Finite L] {s : Stages}

structure Trial (g : Colours L s) (f : Frame) (k : ℕ) where
  chain : ∀ i, i ≠ ⊥ → TestChain (g.A (k+1) i) (s.S (k+1)) (f.W (k+1))
  first : ∀ x ∈ f.K (k+1), ∀ a, f.left k x ∉ old g k a →
    ∃ i, ∃ hi : i ≠ ⊥, ¬ i ≤ a ∧ ∀ u ∈ g.A (k+1) i,
      (s.S (k+1) ^ (chain i hi).r) u ≠ (chain i hi).P x
  last : ∀ y ∈ f.K (k+1), ∀ i, ∀ hi : i ≠ ⊥, f.right k y ∉ (g.A k i)ᗮ →
    ∃ z ∈ g.A (k+1) i, (s.S (k+1) ^ (chain i hi).r) z = 0 ∧ 0 < (⟪z,y⟫_ℂ).re

omit [Finite L] in
theorem trial_hit {g : Colours L s} {f : Frame} {k : ℕ} (q : Trial g f k)
    {x y : H} (hx : x ∈ f.K (k+1)) (hy : y ∈ f.K (k+1)) {a : L}
    (ready : FiniteTest g k a (f.left k x, f.right k y)) :
    ∃ V ∈ f.W (k+1), 0 < score V x y := by
  obtain ⟨i,hi,outside,hfirst⟩ := q.first x hx a ready.1
  obtain ⟨z,hz,hk,hp⟩ := q.last y hy i hi (ready.2 i outside)
  exact hit (q.chain i hi) hfirst hz hk hp

/-- No uniform positivity across different k is required. -/
def testSet (g : Colours L s) (f : Frame) (k : ℕ) : Set (H × H) :=
  {z | z.1 ∈ f.K (k+1) ∧ z.2 ∈ f.K (k+1) ∧ ‖z‖ ≤ (k:ℝ)+1 ∧
    ∃ a, ∀ b, ¬ FiniteTest g k a b → (1:ℝ)/(k+1) ≤ dist (f.left k z.1, f.right k z.2) b}

theorem test_compact (g : Colours L s) (f : Frame) (k : ℕ)
    [FiniteDimensional ℂ (f.K (k+1))] : IsCompact (testSet g f k) := by
  let K := f.K (k+1)
  letI : ProperSpace K := FiniteDimensional.proper ℂ K
  let j : K × K → H × H := fun z => (z.1.val, z.2.val)
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  have hc := (isCompact_closedBall (0 : K × K) ((k:ℝ)+1)).image hj
  let p : H × H → H × H := fun z => (f.left k z.1, f.right k z.2)
  have hp : Continuous p := ((f.left k).continuous.comp continuous_fst).prodMk
    ((f.right k).continuous.comp continuous_snd)
  have closed (a : L) : IsClosed {z | ∀ b, ¬ FiniteTest g k a b →
      (1:ℝ)/(k+1) ≤ dist (p z) b} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le continuous_const (hp.dist continuous_const)
  refine Eq.mp (congrArg IsCompact ?_) (hc.inter_right (isClosed_iUnion_of_finite closed))
  ext z
  constructor
  · rintro ⟨⟨u, hu', rfl⟩, h⟩
    exact ⟨u.1.property, u.2.property, show ‖u‖ ≤ (k:ℝ)+1 from by
      simpa using hu', Set.mem_iUnion.mp h⟩
  · rintro ⟨hx, hy, hz, a, ha⟩
    let u : K × K := (⟨z.1, hx⟩, ⟨z.2, hy⟩)
    exact ⟨⟨u, by rw [Metric.mem_closedBall, dist_zero_right]; exact hz, rfl⟩,
      Set.mem_iUnion.mpr ⟨a, ha⟩⟩

theorem local_threshold {g : Colours L s} {f : Frame} {k : ℕ}
    [FiniteDimensional ℂ (f.K (k+1))] (q : Trial g f k) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ testSet g f k, ∃ U ∈ f.W (k+1), μ ≤ score U z.1 z.2 := by
  apply positive_minimum _ (test_compact g f k)
  rintro z ⟨hx,hy,_,a,ha⟩
  apply trial_hit q hx hy (a := a)
  by_contra hn
  have h := ha _ hn
  rw [dist_self] at h
  exact (not_le.mpr (by positivity)) h

#print axioms hit
#print axioms trial_hit
#print axioms test_compact
#print axioms local_threshold
end
end JoinLimit

namespace JoinLimit
noncomputable section
open Filter Topology Submodule
open scoped InnerProductSpace
variable {L : Type} [SemilatticeSup L] [OrderBot L] [Finite L] {s : Stages}

/-- The value here is obtained purely at the tested level. -/
def margin {g : Colours L s} {f : Frame} {k : ℕ}
    [FiniteDimensional ℂ (f.K (k+1))] (q : Trial g f k) : ℝ :=
  Classical.choose (local_threshold q)

def Scheduled (g : Colours L s) (f : Frame) (fin : ∀ k, FiniteDimensional ℂ (f.K k)) :=
  ∀ n, ∃ k ≥ n, ∃ q : Trial g f k,
    4 * f.rem (k+1) * ((k:ℝ)+1) ≤ @margin _ _ _ _ _ g f k (fin (k+1)) q

theorem checks_of_schedule {g : Colours L s} {f : Frame} (fin : ∀ k, FiniteDimensional ℂ (f.K k))
    (h : Scheduled g f fin) : Checks g f := by
  intro n
  obtain ⟨k,hk,q,hq⟩ := h n
  letI := fin (k+1)
  have hm := Classical.choose_spec (local_threshold q)
  exact ⟨k,hk,margin q,hm.1,hq,fun x hx y hy hxy a ha => hm.2 (x,y) ⟨hx,hy,hxy,a,ha⟩⟩

def SplitNorm (s : Stages) (f : Frame) :=
  ∀ n, ∀ A ∈ f.W n, ∀ B ∈ f.W n, ∃ D : Op,
    (∀ x ∈ f.K (n+1), ∀ y ∈ f.K (n+1), score D x y =
      (score A (f.left n x) (f.left n y) + score B (f.right n x) (f.right n y))/2) ∧
    ∃ C ∈ f.W (n+1), Priced s (n+1) (f.tol (n+1)) C ∧ ‖D-C‖ ≤ f.rem n - f.rem (n+1)

theorem splits_of_norm {f : Frame} (p : SplitNorm s f) : Splits s f := by
  intro n A ha B hb
  obtain ⟨D,hD,C,hC,price,err⟩ := p n A ha B hb
  refine ⟨C,hC,price,?_⟩
  intro x hx y hy
  rw [← hD x hx y hy]
  have h0 := (Tower.score_le (D-C) x y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right err (norm_nonneg _)) (norm_nonneg _))
  have prod : ‖x‖ * ‖y‖ ≤ mass x y := by
    unfold mass
    nlinarith [sq_nonneg (‖x‖-‖y‖), sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  have he := mul_le_mul_of_nonneg_left prod (sub_nonneg.mpr (f.dec (Nat.le_succ n)))
  simp only [score, ContinuousLinearMap.sub_apply, inner_sub_left, Complex.sub_re] at h0 ⊢
  linarith only [h0,he]

/-- The remaining data for the finite chain construction; no target operator,
    limiting invariant subspaces, separation or spectral statement is an input. -/
structure Recipe (L : Type) [SemilatticeSup L] [OrderBot L] [Finite L] where
  stages : Stages
  geom : LocalGeometry L
  stable : ∀ n i, Invariant (stages.S n) (geom.A n i)
  frame : Frame
  same : frame.K = geom.K
  fin : ∀ n, FiniteDimensional ℂ (frame.K n)
  interpolation : SplitNorm stages frame
  schedule : Scheduled (geom.colours stages stable) frame fin

theorem recipe_suffices (q : Recipe L) : Goal L := by
  exact local_reduction ⟨q.stages,q.geom,q.stable,q.frame,q.same,q.fin,
    splits_of_norm q.interpolation, checks_of_schedule q.fin q.schedule⟩

theorem diamond_recipe (q : Recipe Diamond) : Goal Diamond := recipe_suffices q

#print axioms checks_of_schedule
#print axioms splits_of_norm
#print axioms recipe_suffices
#print axioms diamond_recipe
#check @recipe_suffices
#check @diamond_recipe
end
end JoinLimit
