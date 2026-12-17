import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.IsLUB

set_option autoImplicit false

open Set Filter TopologicalSpace Topology
namespace ThinSplit

variable {X : Type} [MetricSpace X] [SecondCountableTopology X]

/-- A set need not be measurable for all but countably many of its points
to be points of uncountable local multiplicity. -/
theorem kernel (S : Set X) (hu : ¬ S.Countable) :
    ∃ D : Set X, D ⊆ S ∧ ¬ D.Countable ∧
      ∀ x ∈ D, ∀ U ∈ 𝓝 x, ¬ (U ∩ S).Countable := by
  obtain ⟨b, hb, _, hbase⟩ := exists_countable_basis X
  let v := {U ∈ b | (U ∩ S).Countable}
  let V := ⋃ U ∈ v, U
  have hv : (V ∩ S).Countable := by
    simp only [V, iUnion_inter]
    apply Set.Countable.biUnion
    · exact hb.mono inter_subset_left
    · exact fun _ h => h.2
  refine ⟨S \ V, fun _ h => h.1, ?_, ?_⟩
  · intro h
    apply hu
    rw [inter_comm] at hv
    simpa only [inter_union_diff] using hv.union h
  intro x hx U hU hct
  obtain ⟨W, hw, hxw, hsub⟩ := hbase.mem_nhds_iff.mp hU
  have hwv : W ∈ v := ⟨hw, hct.mono (inter_subset_inter_left S hsub)⟩
  exact hx.2 (mem_biUnion hwv hxw)

/-- A node is an open region supporting an uncountable part of `S`. -/
abbrev Node (S : Set X) := {U : Set X // IsOpen U ∧ ¬ (U ∩ S).Countable}

def Inside {S : Set X} (U V : Node S) (ε : ℝ) : Prop :=
  closure V.val ⊆ U.val ∧ ∀ x ∈ V.val, ∀ y ∈ V.val, dist x y ≤ ε

omit [SecondCountableTopology X] in
theorem small {S : Set X} (U : Node S) (ε : ℝ) (hε : 0 < ε)
    (x : X) (hx : x ∈ U.val) (hlocal : ∀ W ∈ 𝓝 x, ¬ (W ∩ (U.val ∩ S)).Countable)
    (A : Set X) (ha : A ∈ 𝓝 x) :
    ∃ V : Node S, Inside U V ε ∧ V.val ⊆ A := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (U.property.1.mem_nhds hx) ha)
  let t := min (r / 2) (ε / 2)
  have ht : 0 < t := lt_min (half_pos hr) (half_pos hε)
  have ht' : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hct : ¬ (Metric.ball x t ∩ S).Countable := by
    intro h
    apply hlocal (Metric.ball x t) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self ht))
    exact h.mono (inter_subset_inter_right _ inter_subset_right)
  have hsub : closure (Metric.ball x t) ⊆ U.val ∩ A :=
    Metric.closure_ball_subset_closedBall.trans ((Metric.closedBall_subset_ball ht').trans hs)
  refine ⟨⟨Metric.ball x t, Metric.isOpen_ball, hct⟩,
    ⟨hsub.trans inter_subset_left, ?_⟩, subset_closure.trans (hsub.trans inter_subset_right)⟩
  intro u hu v hv
  have hu' := Metric.mem_ball.mp hu
  have hv' := Metric.mem_ball.mp hv
  exact (dist_triangle_right u v x).trans ((add_le_add (hu'.le.trans (min_le_right _ _))
    (hv'.le.trans (min_le_right _ _))).trans_eq (add_halves ε))

theorem split (R : X → X → Prop) (ho : IsOpen {p : X × X | R p.1 p.2})
    (hs : ∀ x y, R x y → R y x) (S : Set X)
    (hc : ∀ A : Set X, A ⊆ S → (∀ x ∈ A, ∀ y ∈ A, ¬ R x y) → A.Countable)
    (U : Node S) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : Bool → Node S, (∀ b, Inside U (d b) ε) ∧
      ∀ i j, i ≠ j → ∀ x ∈ (d i).val, ∀ y ∈ (d j).val, R x y := by
  obtain ⟨D, hD, hunc, hloc⟩ := kernel _ U.property.2
  have hp : ∃ x ∈ D, ∃ y ∈ D, R x y := by
    by_contra! h
    exact hunc (hc D (hD.trans inter_subset_right) h)
  obtain ⟨x, hx, y, hy, hxy⟩ := hp
  obtain ⟨A, B, ha, hb, hxa, hyb, hab⟩ := isOpen_prod_iff.mp ho x y hxy
  obtain ⟨V, hv, hva⟩ := small U ε hε x (hD hx).1 (hloc x hx) A (ha.mem_nhds hxa)
  obtain ⟨W, hw, hwb⟩ := small U ε hε y (hD hy).1 (hloc y hy) B (hb.mem_nhds hyb)
  refine ⟨fun b => if b then W else V, ?_, ?_⟩
  · rintro (_ | _)
    · exact hv
    · exact hw
  rintro (_ | _) (_ | _) hij a ha' b hb' <;> try contradiction
  · exact hab (show (a,b) ∈ A ×ˢ B from ⟨hva ha', hwb hb'⟩)
  · exact hs b a (hab (show (b,a) ∈ A ×ˢ B from ⟨hva hb', hwb ha'⟩))

omit [SecondCountableTopology X] in
theorem branch [CompleteSpace X] {S : Set X} (V : ℕ → Node S) (u : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 0))
    (step : ∀ n, Inside (V n) (V (n+1)) (u n)) :
    ∃ x : X, ∀ n, x ∈ (V n).val := by
  have hne : ∀ n, (V n).val.Nonempty := by
    intro n
    by_contra hn
    apply (V n).property.2
    simp [Set.not_nonempty_iff_eq_empty.mp hn]
  choose v hv using hne
  have ha : Antitone fun n => (V n).val := by
    apply antitone_nat_of_succ_le
    exact fun n => subset_closure.trans (step n).1
  have hm : ∀ n m, n ≤ m → v m ∈ (V n).val := fun _ m h => ha h (hv m)
  have hcv : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (gt_mem_nhds hε))
    refine ⟨N+1, fun m hm' n hn' => ?_⟩
    exact ((step N).2 _ (hm _ m hm') _ (hm _ n hn')).trans_lt (hN N le_rfl)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcv
  exact ⟨x, fun n => (step n).1 (mem_closure_of_tendsto hx (eventually_atTop.mpr
    ⟨n+1, hm (n+1)⟩))⟩

/-- The limits can lie outside the original set `S`. Openness is used on
the two child regions, not by passing the relation to arbitrary limits. -/
theorem cantor [CompleteSpace X] (R : X → X → Prop)
    (ho : IsOpen {p : X × X | R p.1 p.2})
    (hs : ∀ x y, R x y → R y x) (_hir : ∀ x, ¬ R x x)
    (S : Set X) (hu : ¬ S.Countable)
    (hc : ∀ A : Set X, A ⊆ S → (∀ x ∈ A, ∀ y ∈ A, ¬ R x y) → A.Countable) :
    ∃ f : (ℕ → Bool) → X, ∀ i j, i ≠ j → R (f i) (f j) := by
  classical
  obtain ⟨u, _, hpos, hzero⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  choose d hstep hsep using fun (U : Node S) (n : ℕ) => split R ho hs S hc U (u n) (hpos n).1
  let start : Node S := ⟨univ, isOpen_univ, by simpa using hu⟩
  let V (i : ℕ → Bool) : ℕ → Node S := Nat.rec start (fun n v => d v n (i n))
  have step : ∀ i n, Inside (V i n) (V i (n+1)) (u n) :=
    fun i n => hstep (V i n) n (i n)
  choose f hf using fun i => branch (V i) u hzero (step i)
  refine ⟨f, ?_⟩
  intro i j hij
  have hex : ∃ n, i n ≠ j n := Function.ne_iff.mp hij
  have eq : ∀ m, m ≤ Nat.find hex → V i m = V j m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      change d (V i m) m (i m) = d (V j m) m (j m)
      rw [ih (Nat.le_of_succ_le hm), not_not.mp (Nat.find_min hex hm)]
  have hj := hf j (Nat.find hex + 1)
  change f j ∈ (d (V j (Nat.find hex)) (Nat.find hex) (j (Nat.find hex))).val at hj
  rw [← eq _ le_rfl] at hj
  exact hsep (V i (Nat.find hex)) (Nat.find hex) _ _ (Nat.find_spec hex)
    _ (hf i (Nat.find hex + 1)) _ hj

#print axioms kernel
#print axioms small
#print axioms split
#print axioms branch
#print axioms cantor

end ThinSplit
