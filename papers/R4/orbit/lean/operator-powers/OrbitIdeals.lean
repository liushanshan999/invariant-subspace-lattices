import OrbitClosed
set_option autoImplicit false
noncomputable section
namespace OrbitClosed
open Filter Topology Set Polynomial
variable {P : Type} [SemilatticeSup P] [OrderBot P]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `approx n m I` denotes the corrected retraction from head `m`
to head `n`, extended by the ordinary truncation at `m`. Its increment
uses the entire corrected prefix. No infinite retraction is supplied. -/
structure FiniteHeads (P E : Type) [SemilatticeSup P] [OrderBot P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] where
  L : ℕ → Idl P → Submodule ℂ E
  traces : ℕ → Finset P
  trace : ∀ n I J, (∀ i ∈ traces n, I.val i = J.val i) → L n I = L n J
  closed : ∀ n I, IsClosed (L n I : Set E)
  mono : ∀ n I J, Below I J → L n I ≤ L n J
  increasing : ∀ I n m, n ≤ m → L n I ≤ L m I
  approx : ℕ → ℕ → Idl P → E →L[ℂ] E
  finite : ∀ n m I J, (∀ i ∈ traces m, I.val i = J.val i) → approx n m I = approx n m J
  b : ℕ → ℝ
  pos : ∀ n, 0 ≤ b n
  vanish : Tendsto b atTop (𝓝 0)
  step : ∀ n m I, n ≤ m →
    dist (approx n (m+1) I) (approx n m I) ≤ b m - b (m+1)
  trunc : ∀ I x, Tendsto (fun n => approx n n I x) atTop (𝓝 x)
  fixes : ∀ n m I J, n ≤ m → ∀ x ∈ L n J, approx n m I x = x
  maps : ∀ n m I, n ≤ m → ∀ x ∈ L m I, approx n m I x ∈ L n I
  test : ℕ → P → E →ₗ[ℂ] E
  miss : ∀ n i J, J.val i ≠ true → ∀ x ∈ L n J, test n i x = 0
  hit : ∀ I i, I.val i = true → i ≠ ⊥ → ∀ᶠ n in atTop, ∃ x ∈ L n I, test n i x ≠ 0

namespace FiniteHeads
variable (d : FiniteHeads P E)

theorem tail (n k m : ℕ) (I : Idl P) (hk : n ≤ k) (hm : k ≤ m) :
    dist (d.approx n m I) (d.approx n k I) ≤ d.b k - d.b m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    refine (dist_triangle _ (d.approx n m I) _).trans ?_
    have hs := d.step n m I (hk.trans hm)
    linarith only [hs,ih]

variable [CompleteSpace E]

theorem retractions (n : ℕ) :
    ∃ Q : Idl P → E →L[ℂ] E, TendstoUniformly (d.approx n) Q atTop ∧
      ∀ I k, n ≤ k → dist (Q I) (d.approx n k I) ≤ d.b k := by
  have cauchy (I : Idl P) : CauchySeq (fun m => d.approx n m I) := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨k,hk,hb⟩ := ((eventually_ge_atTop n).and
      (d.vanish.eventually (gt_mem_nhds (half_pos he)))).exists
    refine ⟨k,fun i hi j hj => ?_⟩
    refine (dist_triangle_right _ _ (d.approx n k I)).trans_lt ?_
    have a := d.tail n k i I hk hi
    have b := d.tail n k j I hk hj
    change d.b k < ε / 2 at hb
    linarith only [hb,a,b,d.pos i,d.pos j]
  choose Q hQ using fun I => cauchySeq_tendsto_of_complete (cauchy I)
  have estimate (I : Idl P) (k : ℕ) (hk : n ≤ k) :
      dist (Q I) (d.approx n k I) ≤ d.b k := by
    apply le_of_tendsto ((hQ I).dist (tendsto_const_nhds (x := d.approx n k I)))
    filter_upwards [eventually_ge_atTop k] with m hm
    exact (d.tail n k m I hk hm).trans (sub_le_self _ (d.pos m))
  refine ⟨Q,Metric.tendstoUniformly_iff.mpr ?_,estimate⟩
  intro ε he
  filter_upwards [eventually_ge_atTop n,d.vanish.eventually (gt_mem_nhds he)] with k hk hb
  exact fun I => (estimate I k hk).trans_lt hb

def space (I : Idl P) : Submodule ℂ E := (⨆ m, d.L m I).topologicalClosure

def toHeads : Heads P E := by
  choose R hR using d.retractions
  have lim (n : ℕ) (I : Idl P) (x : E) :
      Tendsto (fun m => d.approx n m I x) atTop (𝓝 (R n I x)) := by
    have cont : Continuous (fun T : E →L[ℂ] E => T x) :=
      continuous_id.clm_apply continuous_const
    exact (cont.tendsto _).comp ((hR n).1.tendsto_at I)
  refine { M := d.space
           L := d.L
           traces := d.traces
           trace := d.trace
           closed := d.closed
           mono := d.mono
           R := R
           approx := d.approx
           finite := d.finite
           uniform := fun n => (hR n).1
           limit := fun I => Submodule.isClosed_topologicalClosure _
           test := d.test
           miss := d.miss
           hit := d.hit
           sub := ?_
           trunc := ?_
           fixes := ?_
           maps := ?_ }
  · intro n I
    exact (le_iSup (fun m => d.L m I) n).trans (Submodule.le_topologicalClosure _)
  · intro I x
    have a : Tendsto (fun n => R n I x - d.approx n n I x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (show Tendsto (fun n => d.b n * ‖x‖)
        atTop (𝓝 0) by simpa using d.vanish.mul_const ‖x‖)
      have hb := (hR n).2 I n le_rfl
      rw [dist_eq_norm] at hb
      exact ((R n I - d.approx n n I).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    simpa only [sub_add_cancel, zero_add] using a.add (d.trunc I x)
  · intro n I J x hx
    exact tendsto_nhds_unique (lim n I x) (tendsto_const_nhds.congr'
      ((eventually_ge_atTop n).mono fun m hm => (d.fixes n m I J hm x hx).symm))
  · intro n I
    change d.space I ≤ (d.L n I).comap (R n I).toLinearMap
    apply Submodule.topologicalClosure_minimal
    · apply iSup_le
      intro k x hx
      apply (d.closed n I).mem_of_tendsto (lim n I x)
      filter_upwards [eventually_ge_atTop n,eventually_ge_atTop k] with m hm hk
      exact d.maps n m I hm x (d.increasing I k m hk hx)
    · exact (d.closed n I).preimage (R n I).continuous

theorem closure_junction (I : Idl P) :
    d.toHeads.M I = (⨆ m, d.L m I).topologicalClosure := rfl

end FiniteHeads

open OrbitLimit

variable {A : Type} {F : A → Type} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℂ (F i)]

theorem finite_realization [Countable P] [∀ i, CompleteSpace (F i)]
    (s : ∀ i, Sections (F i)) (visits : ∀ q : ℕ, 0 < q → Visits s q)
    (d : ∀ i, FiniteHeads P (F i)) (w : ∀ i, Heads.Writes (d i).toHeads (s i)) :
    ∃ T : ∀ i, F i →L[ℂ] F i,
      (∀ i, ‖T i‖ ≤ (s i).C) ∧
      (∀ i x, Tendsto (fun j => (s i).S j x) atTop (𝓝 (T i x))) ∧
      (∀ q : ℕ, 0 < q → ∀ p, OrbitPower.Approx T q p) ∧
      ∀ i, (d i).toHeads.Result (T i) :=
  realize_closed s visits (fun i => (d i).toHeads) w

#print axioms FiniteHeads.tail
#print axioms FiniteHeads.retractions
#print axioms FiniteHeads.closure_junction
#print axioms finite_realization
#check @finite_realization
end OrbitClosed
